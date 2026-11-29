/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import GaussCircle.Defs
import Mathlib

/-!
# Proofs for the Gauss Circle Problem

This file proves two classical theorems from `FormalConjectures.Wikipedia.GaussCircleProblem`:
1. `GaussCircleProblem.error_le`: Gauss's classical $O(r)$ lattice-point error bound
   $|N(r) - \pi r^2| \le 2 \sqrt{2} \pi r$ for sufficiently large $r$.
2. `GaussCircleProblem.exact_form_floor`: Jacobi's exact floor formula
   $N(r) = 1 + 4 \sum_{i=0}^{\infty} (\lfloor r^2 / (4i + 1) \rfloor - \lfloor r^2 / (4i + 3) \rfloor)$
   for all $r \ge 0$.
-/

open Filter MeasureTheory
open scoped EuclideanGeometry Real Topology

namespace GaussCircleProof

/- ## Common lattice-circle characterization -/

/-- A point `!₂[x, y]` in `ℝ²` lies in the closed ball of radius `r ≥ 0` around `0`
if and only if `x ^ 2 + y ^ 2 ≤ r ^ 2`. -/
private lemma mem_closedBall_fin2_iff (x y r : ℝ) (hr : 0 ≤ r) :
    !₂[x, y] ∈ Metric.closedBall (0 : ℝ²) r ↔ x ^ 2 + y ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖(!₂[x, y] : ℝ²)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [← hnorm]
  exact (sq_le_sq₀ (norm_nonneg _) hr).symm

/-- The set of integer lattice points inside the closed ball of radius `r`. -/
private def latticeSet (r : ℝ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : ℝ²) r}

private lemma latticeSet_finite (r : ℝ) : (latticeSet r).Finite := by
  by_cases hr : 0 ≤ r
  · let B : Finset (ℤ × ℤ) := Finset.Icc (-⌈r⌉) ⌈r⌉ ×ˢ Finset.Icc (-⌈r⌉) ⌈r⌉
    refine B.finite_toSet.subset ?_
    rintro ⟨m, n⟩ hmn
    simp only [latticeSet, Set.mem_ofPred_eq, mem_closedBall_fin2_iff _ _ _ hr] at hmn
    have hm_sq : (m : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have hn_sq : (n : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
    have hm_abs : |(m : ℝ)| ≤ r :=
      (sq_le_sq₀ (abs_nonneg (m : ℝ)) hr).mp (by simpa [sq_abs] using hm_sq)
    have hn_abs : |(n : ℝ)| ≤ r :=
      (sq_le_sq₀ (abs_nonneg (n : ℝ)) hr).mp (by simpa [sq_abs] using hn_sq)
    have hm1 : (-⌈r⌉ : ℤ) ≤ m := by
      have h1 : -r ≤ (m : ℝ) := (abs_le.mp hm_abs).1
      have h2 : -(⌈r⌉ : ℝ) ≤ -r := neg_le_neg (Int.le_ceil r)
      exact_mod_cast le_trans h2 h1
    have hm2 : m ≤ ⌈r⌉ := by
      exact_mod_cast le_trans (abs_le.mp hm_abs).2 (Int.le_ceil r)
    have hn1 : (-⌈r⌉ : ℤ) ≤ n := by
      have h1 : -r ≤ (n : ℝ) := (abs_le.mp hn_abs).1
      have h2 : -(⌈r⌉ : ℝ) ≤ -r := neg_le_neg (Int.le_ceil r)
      exact_mod_cast le_trans h2 h1
    have hn2 : n ≤ ⌈r⌉ := by
      exact_mod_cast le_trans (abs_le.mp hn_abs).2 (Int.le_ceil r)
    simp [B, hm1, hm2, hn1, hn2]
  · have hEmpty : latticeSet r = ∅ := by
      ext ⟨m, n⟩
      simp only [latticeSet, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (norm_nonneg _)
    rw [hEmpty]
    exact Set.finite_empty

/- ## Part 1: Gauss's $O(r)$ error bound -/

/-- The lattice point `(m, n) ∈ ℤ × ℤ` embedded into `ℂ`. -/
private def toPt (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

/-- The half-open unit square in `ℂ` centered at the integer lattice point `p`. -/
private def unitSq (p : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (p.1 : ℝ) - 1 / 2 ≤ z.re ∧ z.re < (p.1 : ℝ) + 1 / 2 ∧
           (p.2 : ℝ) - 1 / 2 ≤ z.im ∧ z.im < (p.2 : ℝ) + 1 / 2}

private lemma unitSq_eq_preimage (p : ℤ × ℤ) :
    unitSq p =
      Complex.measurableEquivRealProd ⁻¹'
        (Set.Ico ((p.1 : ℝ) - 1 / 2) ((p.1 : ℝ) + 1 / 2) ×ˢ
         Set.Ico ((p.2 : ℝ) - 1 / 2) ((p.2 : ℝ) + 1 / 2)) := by
  ext z
  simp [unitSq, Set.mem_prod, Set.mem_Ico, Complex.measurableEquivRealProd]
  tauto

private lemma unitSq_measurableSet (p : ℤ × ℤ) : MeasurableSet (unitSq p) := by
  rw [unitSq_eq_preimage]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage
    Complex.measurableEquivRealProd.measurable

private lemma volume_unitSq (p : ℤ × ℤ) : volume (unitSq p) = 1 := by
  rw [unitSq_eq_preimage]
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  norm_num

private lemma unitSq_pairwiseDisjoint :
    Pairwise (fun p q => Disjoint (unitSq p) (unitSq q)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro z hzp hzq
  apply hpq
  have h1 : |(p.1 : ℝ) - (q.1 : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hzp.1, hzp.2.1, hzq.1, hzq.2.1]
  have h2 : |(p.2 : ℝ) - (q.2 : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hzp.2.2.1, hzp.2.2.2, hzq.2.2.1, hzq.2.2.2]
  have hp1 : p.1 = q.1 := by
    have hlt1 : p.1 - q.1 < 1 := by exact_mod_cast (abs_lt.mp h1).2
    have hlt2 : -1 < p.1 - q.1 := by exact_mod_cast (abs_lt.mp h1).1
    omega
  have hp2 : p.2 = q.2 := by
    have hlt1 : p.2 - q.2 < 1 := by exact_mod_cast (abs_lt.mp h2).2
    have hlt2 : -1 < p.2 - q.2 := by exact_mod_cast (abs_lt.mp h2).1
    omega
  exact Prod.ext hp1 hp2

private lemma dist_toPt_le_of_mem_unitSq {p : ℤ × ℤ} {z : ℂ} (hz : z ∈ unitSq p) :
    dist z (toPt p) ≤ √2 / 2 := by
  rw [Complex.dist_eq]
  have hnonneg : 0 ≤ √2 / 2 := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, Complex.sq_norm, Complex.normSq_apply]
  have hre : (z - toPt p).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h : |(z - toPt p).re| ≤ 1 / 2 := by
      simp only [Complex.sub_re, toPt, abs_le]
      constructor <;> linarith [hz.1, hz.2.1]
    simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr h
  have him : (z - toPt p).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h : |(z - toPt p).im| ≤ 1 / 2 := by
      simp only [Complex.sub_im, toPt, abs_le]
      constructor <;> linarith [hz.2.2.1, hz.2.2.2]
    simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr h
  have hsq2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsq2]
  nlinarith [sq ((z - toPt p).re), sq ((z - toPt p).im)]

private lemma mem_unitSq_round (z : ℂ) :
    z ∈ unitSq (⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋) := by
  simp only [unitSq, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [Int.floor_le (z.re + 1 / 2)]
  · linarith [Int.lt_floor_add_one (z.re + 1 / 2)]
  · linarith [Int.floor_le (z.im + 1 / 2)]
  · linarith [Int.lt_floor_add_one (z.im + 1 / 2)]

private lemma mem_latticeSet_iff_dist_toPt {p : ℤ × ℤ} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ latticeSet r ↔ dist (toPt p) 0 ≤ r := by
  rw [latticeSet, Set.mem_ofPred_eq, mem_closedBall_fin2_iff _ _ _ hr, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply]
  simp [toPt, sq]

private lemma volume_closedBall_complex_of_nonneg (R : ℝ) (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [Complex.volume_closedBall, mul_comm, hpi, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul Real.pi_nonneg]

/-- Gauss's classical lattice-point error bound: for all `r ≥ 1`,
`|N(r) - π r^2| ≤ 2 √2 π r`. -/
public theorem error_le_proof :
    ∀ᶠ r in Filter.atTop, |GaussCircleProblem.E r| ≤ 2 * √2 * Real.pi * r := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 ≤ r := by linarith
  have hsqrt2_lt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2_ge : (1 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hr_sub : 0 ≤ r - √2 / 2 := by linarith
  have hr_add : 0 ≤ r + √2 / 2 := by positivity
  let F : Finset (ℤ × ℤ) := (latticeSet_finite r).toFinset
  have hF_mem : ∀ p, p ∈ F ↔ p ∈ latticeSet r := fun p => Set.Finite.mem_toFinset _
  have hF_card : F.card = GaussCircleProblem.N r := by
    change F.card = (latticeSet r).ncard
    rw [Set.ncard_eq_toFinset_card _ (latticeSet_finite r)]
  have hvol_union : volume (⋃ p ∈ F, unitSq p) = ENNReal.ofReal (GaussCircleProblem.N r : ℝ) := by
    rw [measure_biUnion_finset (fun p _ q _ hpq => unitSq_pairwiseDisjoint hpq)
      (fun p _ => unitSq_measurableSet p)]
    simp [volume_unitSq, hF_card]
  -- Upper bound: union of unit squares is contained in ball of radius `r + √2 / 2`.
  have hsub_upper : (⋃ p ∈ F, unitSq p) ⊆ Metric.closedBall (0 : ℂ) (r + √2 / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨p, hpF, hzp⟩
    rw [Metric.mem_closedBall]
    have hp_dist : dist (toPt p) 0 ≤ r := (mem_latticeSet_iff_dist_toPt hr0).mp ((hF_mem p).mp hpF)
    calc dist z 0 ≤ dist z (toPt p) + dist (toPt p) 0 := dist_triangle z (toPt p) 0
      _ ≤ √2 / 2 + r := add_le_add (dist_toPt_le_of_mem_unitSq hzp) hp_dist
      _ = r + √2 / 2 := add_comm _ _
  have hN_le : (GaussCircleProblem.N r : ℝ) ≤ Real.pi * (r + √2 / 2) ^ 2 := by
    have hvol := measure_mono (μ := volume) hsub_upper
    rw [hvol_union, volume_closedBall_complex_of_nonneg _ hr_add] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  -- Lower bound: ball of radius `r - √2 / 2` is contained in union of unit squares.
  have hsub_lower : Metric.closedBall (0 : ℂ) (r - √2 / 2) ⊆ (⋃ p ∈ F, unitSq p) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    let p : ℤ × ℤ := (⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋)
    have hzp : z ∈ unitSq p := mem_unitSq_round z
    have hp_dist : dist (toPt p) 0 ≤ r := by
      calc dist (toPt p) 0 ≤ dist (toPt p) z + dist z 0 := dist_triangle (toPt p) z 0
        _ = dist z (toPt p) + dist z 0 := by rw [dist_comm]
        _ ≤ √2 / 2 + (r - √2 / 2) := add_le_add (dist_toPt_le_of_mem_unitSq hzp) hz
        _ = r := by ring
    have hpF : p ∈ F := (hF_mem p).mpr ((mem_latticeSet_iff_dist_toPt hr0).mpr hp_dist)
    exact Set.mem_biUnion hpF hzp
  have hle_N : Real.pi * (r - √2 / 2) ^ 2 ≤ (GaussCircleProblem.N r : ℝ) := by
    have hvol := measure_mono (μ := volume) hsub_lower
    rw [hvol_union, volume_closedBall_complex_of_nonneg _ hr_sub] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hvol
  -- Combine upper and lower bounds.
  have hsq2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hhalf_le : Real.pi / 2 ≤ √2 * Real.pi * r := by
    have h1 : Real.pi ≤ √2 * Real.pi := by nlinarith
    have h2 : √2 * Real.pi ≤ √2 * Real.pi * r := by nlinarith
    linarith
  rw [GaussCircleProblem.E, abs_le]
  constructor
  · have h1 : Real.pi * (r - √2 / 2) ^ 2 = Real.pi * r ^ 2 - √2 * Real.pi * r + Real.pi / 2 := by
      calc Real.pi * (r - √2 / 2) ^ 2
          = Real.pi * (r ^ 2 - √2 * r + (√2 / 2) ^ 2) := by ring
        _ = Real.pi * (r ^ 2 - √2 * r + 1 / 2) := by rw [hsq2]
        _ = Real.pi * r ^ 2 - √2 * Real.pi * r + Real.pi / 2 := by ring
    nlinarith
  · have h2 : Real.pi * (r + √2 / 2) ^ 2 = Real.pi * r ^ 2 + √2 * Real.pi * r + Real.pi / 2 := by
      calc Real.pi * (r + √2 / 2) ^ 2
          = Real.pi * (r ^ 2 + √2 * r + (√2 / 2) ^ 2) := by ring
        _ = Real.pi * (r ^ 2 + √2 * r + 1 / 2) := by rw [hsq2]
        _ = Real.pi * r ^ 2 + √2 * Real.pi * r + Real.pi / 2 := by ring
    nlinarith

/- ## Part 2: Jacobi's two-square theorem and the exact floor formula -/

section JacobiTwoSquares

local notation "ℤ[i]" => GaussianInt

/-- The imaginary unit `i ∈ ℤ[i]`. -/
private def iG : ℤ[i] := ⟨0, 1⟩

/-- The four units `{1, -1, i, -i}` of `ℤ[i]`. -/
private def unitSet : Finset ℤ[i] := {1, -1, iG, -iG}

private lemma unitSet_card : unitSet.card = 4 := by
  decide

private lemma norm_def' (z : ℤ[i]) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def, sq]

private lemma mem_unitSet_iff_isUnit (u : ℤ[i]) : u ∈ unitSet ↔ IsUnit u := by
  rw [← Zsqrtd.norm_eq_one_iff]
  constructor
  · intro hu
    simp only [unitSet, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  · intro h
    have hnorm : u.re ^ 2 + u.im ^ 2 = 1 := by
      rw [← norm_def', ← GaussianInt.abs_natCast_norm u, h]
      rfl
    have hre_le : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
    have him_le : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.re]
    have hre_cases : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
      have : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have him_cases : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
      have : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    simp only [unitSet, Finset.mem_insert, Finset.mem_singleton]
    rcases hre_cases with hre | hre | hre <;> rcases him_cases with him | him | him
    · norm_num [hre, him] at hnorm
    · right; left; ext <;> simp [hre, him]
    · norm_num [hre, him] at hnorm
    · right; right; right; ext <;> simp [iG, hre, him]
    · norm_num [hre, him] at hnorm
    · right; right; left; ext <;> simp [iG, hre, him]
    · norm_num [hre, him] at hnorm
    · left; ext <;> simp [hre, him]
    · norm_num [hre, him] at hnorm

/-- Canonical first-quadrant predicate for nonzero Gaussian integers: `re > 0` and `im ≥ 0`. -/
private def IsFirstQuad (z : ℤ[i]) : Prop := 0 < z.re ∧ 0 ≤ z.im

/-- Explicit unit normalizer sending every nonzero `z ∈ ℤ[i]` into its unique associate
in the first quadrant `{z | z.re > 0 ∧ z.im ≥ 0}`. -/
private def fq (z : ℤ[i]) : ℤ[i] :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if z.re ≤ 0 ∧ 0 < z.im then ⟨z.im, -z.re⟩
  else if z.re < 0 ∧ z.im ≤ 0 then -z
  else ⟨-z.im, z.re⟩

private lemma isFirstQuad_fq {z : ℤ[i]} (hz : z ≠ 0) : IsFirstQuad (fq z) := by
  unfold fq IsFirstQuad
  split_ifs with h1 h2 h3
  · exact h1
  · exact ⟨h2.2, by linarith [h2.1]⟩
  · exact ⟨by simp; linarith [h3.1], by simp; linarith [h3.2]⟩
  · have hnz : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (Zsqrtd.ext h.1 h.2)
    refine ⟨?_, ?_⟩
    · simp only
      by_contra h
      push Not at h
      have him0 : 0 ≤ z.im := by linarith
      rcases lt_or_eq_of_le him0 with him_pos | him_zero
      · rcases le_or_gt z.re 0 with hre | hre
        · exact h2 ⟨hre, him_pos⟩
        · exact h1 ⟨hre, le_of_lt him_pos⟩
      · rcases hnz with hre | him
        · rcases lt_or_gt_of_ne hre with hlt | hgt
          · exact h3 ⟨hlt, by omega⟩
          · exact h1 ⟨hgt, by omega⟩
        · exact him him_zero.symm
    · simp only
      by_contra h
      push Not at h
      rcases le_or_gt z.im 0 with him | him
      · exact h3 ⟨h, him⟩
      · exact h2 ⟨le_of_lt h, him⟩

private lemma exists_unit_mul_fq (z : ℤ[i]) : ∃ u ∈ unitSet, u * fq z = z := by
  unfold fq
  split_ifs with h1 h2 h3
  · exact ⟨1, by decide, one_mul z⟩
  · refine ⟨iG, by decide, ?_⟩
    ext <;> simp [iG]
  · refine ⟨-1, by decide, ?_⟩
    simp
  · refine ⟨-iG, by decide, ?_⟩
    ext <;> simp [iG]

private lemma associated_fq (z : ℤ[i]) : Associated (fq z) z := by
  rcases exists_unit_mul_fq z with ⟨u, hu, heq⟩
  have hunit : IsUnit u := (mem_unitSet_iff_isUnit u).mp hu
  rcases hunit with ⟨u', rfl⟩
  exact ⟨u', by rw [mul_comm, heq]⟩

private lemma norm_fq (z : ℤ[i]) : (fq z).norm = z.norm := by
  rcases exists_unit_mul_fq z with ⟨u, hu, heq⟩
  have hunit : u.norm = 1 := by
    have := (mem_unitSet_iff_isUnit u).mp hu
    rw [← Zsqrtd.norm_eq_one_iff] at this
    rw [← GaussianInt.abs_natCast_norm u, this]
    rfl
  conv_rhs => rw [← heq]
  rw [Zsqrtd.norm_mul, hunit, one_mul]

private lemma fq_eq_self_of_isFirstQuad {z : ℤ[i]} (hz : IsFirstQuad z) : fq z = z := by
  unfold fq
  exact if_pos hz

private lemma eq_of_isFirstQuad_of_associated {z w : ℤ[i]}
    (hz : IsFirstQuad z) (hw : IsFirstQuad w) (h : Associated z w) : z = w := by
  rcases h with ⟨u, hu⟩
  have hmem : (u : ℤ[i]) ∈ unitSet := (mem_unitSet_iff_isUnit (u : ℤ[i])).mpr u.isUnit
  simp only [unitSet, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h1 | h1 | h1
  · simpa [h1] using hu
  · exfalso
    have hre : w.re = -z.re := by
      have := congr_arg Zsqrtd.re hu
      simpa [h1] using this.symm
    linarith [hz.1, hw.1]
  · exfalso
    have hre : w.re = -z.im := by
      have := congr_arg Zsqrtd.re hu
      simpa [h1, iG] using this.symm
    linarith [hz.2, hw.1]
  · exfalso
    have him : w.im = -z.re := by
      have := congr_arg Zsqrtd.im hu
      simpa [h1, iG] using this.symm
    linarith [hz.1, hw.2]

private lemma fq_eq_of_associated {z w : ℤ[i]} (h : Associated z w) : fq z = fq w := by
  by_cases hz : z = 0
  · subst hz
    have hw : w = 0 := by
      rcases h with ⟨u, hu⟩
      simpa using hu.symm
    subst hw; rfl
  · have hw : w ≠ 0 := by
      intro h0
      subst h0
      rcases h with ⟨u, hu⟩
      exact hz (by simpa [u.ne_zero] using hu)
    exact eq_of_isFirstQuad_of_associated (isFirstQuad_fq hz) (isFirstQuad_fq hw)
      ((associated_fq z).trans (h.trans (associated_fq w).symm))

private lemma unit_mul_eq_imp_eq {u₁ u₂ w₁ w₂ : ℤ[i]}
    (hu₁ : u₁ ∈ unitSet) (hu₂ : u₂ ∈ unitSet)
    (hw₁ : IsFirstQuad w₁) (hw₂ : IsFirstQuad w₂)
    (heq : u₁ * w₁ = u₂ * w₂) : u₁ = u₂ ∧ w₁ = w₂ := by
  have hassoc : Associated w₁ w₂ := by
    rcases (mem_unitSet_iff_isUnit u₁).mp hu₁ with ⟨a, rfl⟩
    rcases (mem_unitSet_iff_isUnit u₂).mp hu₂ with ⟨b, rfl⟩
    refine ⟨b⁻¹ * a, ?_⟩
    have h1 : (b⁻¹ : ℤ[i]ˣ) * ((a : ℤ[i]) * w₁) = (b⁻¹ : ℤ[i]ˣ) * ((b : ℤ[i]) * w₂) := by
      rw [heq]
    have h2 : ((b⁻¹ * a : ℤ[i]ˣ) : ℤ[i]) * w₁ = w₂ := by
      simpa [mul_assoc] using h1
    rw [mul_comm, h2]
  have hw : w₁ = w₂ := eq_of_isFirstQuad_of_associated hw₁ hw₂ hassoc
  subst hw
  have hw_ne : w₁ ≠ 0 := by
    intro h0
    have : w₁.re = 0 := by simp [h0]
    linarith [hw₁.1]
  exact ⟨mul_right_cancel₀ hw_ne heq, rfl⟩

/-- The finite set of first-quadrant Gaussian integers of norm `k`. -/
private def FQSet (k : ℕ) : Finset ℤ[i] :=
  ((Finset.Icc (1 : ℤ) k ×ˢ Finset.Icc (0 : ℤ) k).image (fun p => (⟨p.1, p.2⟩ : ℤ[i]))).filter
    (fun z => z.norm = k)

private lemma mem_FQSet {k : ℕ} {z : ℤ[i]} :
    z ∈ FQSet k ↔ IsFirstQuad z ∧ z.norm = k := by
  simp only [FQSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    IsFirstQuad]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, rfl⟩, hnorm⟩
    exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, hnorm⟩
  · rintro ⟨⟨hre, him⟩, hnorm⟩
    refine ⟨⟨⟨z.re, z.im⟩, ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, by cases z; rfl⟩, hnorm⟩
    · have hsq : z.re ^ 2 + z.im ^ 2 = (k : ℤ) := by rw [← norm_def', hnorm]
      nlinarith [sq_nonneg z.im]
    · have hsq : z.re ^ 2 + z.im ^ 2 = (k : ℤ) := by rw [← norm_def', hnorm]
      nlinarith [sq_nonneg z.re]

/-- Number of first-quadrant Gaussian integers of norm `k`. -/
private def a (k : ℕ) : ℕ := (FQSet k).card

private lemma a_zero : a 0 = 0 := by
  rw [a, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_FQSet] at hz
  have hsq : z.re ^ 2 + z.im ^ 2 = 0 := by rw [← norm_def', hz.2]; rfl
  nlinarith [hz.1.1, sq_nonneg z.im]

private lemma a_one : a 1 = 1 := by
  have h : FQSet 1 = {1} := by
    ext z
    rw [mem_FQSet, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hre, him⟩, hnorm⟩
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← norm_def', hnorm]; rfl
      have hre1 : z.re = 1 := by nlinarith
      have him0 : z.im = 0 := by nlinarith
      ext <;> simp [hre1, him0]
    · rintro rfl
      exact ⟨⟨by decide, by decide⟩, by decide⟩
  rw [a, h, Finset.card_singleton]

/-- Number of integer solutions `(m, n) ∈ ℤ × ℤ` to `m ^ 2 + n ^ 2 = k`. -/
private def r2Finset (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = k)

private lemma mem_r2Finset {k : ℕ} {p : ℤ × ℤ} :
    p ∈ r2Finset k ↔ p.1 ^ 2 + p.2 ^ 2 = (k : ℤ) := by
  simp only [r2Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩
    · nlinarith [sq_nonneg p.2, sq_nonneg (p.1 + 1)]
    · nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1)]
    · nlinarith [sq_nonneg p.1, sq_nonneg (p.2 + 1)]
    · nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1)]

private lemma r2Finset_card_eq_four_mul_a {k : ℕ} (hk : 1 ≤ k) :
    (r2Finset k).card = 4 * a k := by
  have hcard : (unitSet ×ˢ FQSet k).card = 4 * a k := by
    rw [Finset.card_product, unitSet_card, a]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun (uw : ℤ[i] × ℤ[i]) _ => ((uw.1 * uw.2).re, (uw.1 * uw.2).im))
    ?_ ?_ ?_
  · rintro ⟨u, w⟩ hmem
    simp only [Finset.mem_product, mem_FQSet] at hmem
    rw [mem_r2Finset]
    have hu_norm : u.norm = 1 := by
      have h1 := (mem_unitSet_iff_isUnit u).mp hmem.1
      rw [← Zsqrtd.norm_eq_one_iff] at h1
      rw [← GaussianInt.abs_natCast_norm u, h1]; rfl
    have hmul : (u * w).norm = (k : ℤ) := by
      rw [Zsqrtd.norm_mul, hu_norm, one_mul, hmem.2.2]
    simpa [norm_def'] using hmul
  · rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
    simp only [Finset.mem_product, mem_FQSet] at h1 h2
    have hprod : u₁ * w₁ = u₂ * w₂ := by
      apply Zsqrtd.ext
      · exact congr_arg Prod.fst heq
      · exact congr_arg Prod.snd heq
    have ⟨hu, hw⟩ := unit_mul_eq_imp_eq h1.1 h2.1 h1.2.1 h2.2.1 hprod
    exact Prod.ext hu hw
  · rintro ⟨m, n⟩ hmn
    rw [mem_r2Finset] at hmn
    let z : ℤ[i] := ⟨m, n⟩
    have hz_norm : z.norm = k := by simpa [norm_def', z] using hmn
    have hz_ne : z ≠ 0 := by
      intro h0
      have : (k : ℤ) = 0 := by rw [← hz_norm, h0]; rfl
      omega
    rcases exists_unit_mul_fq z with ⟨u, hu, heq⟩
    refine ⟨(u, fq z), ?_, ?_⟩
    · simp only [Finset.mem_product, mem_FQSet]
      exact ⟨hu, isFirstQuad_fq hz_ne, by rw [norm_fq, hz_norm]⟩
    · simp [heq, z]

/- ### Multiplicativity of `a` -/

private lemma star_natCast_gaussianInt (n : ℕ) : star (n : ℤ[i]) = (n : ℤ[i]) := by
  ext <;> simp

private lemma norm_dvd_of_dvd {x y : ℤ[i]} (h : x ∣ y) : x.norm.natAbs ∣ y.norm.natAbs := by
  rcases h with ⟨c, rfl⟩
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

private lemma gcd_mul_eq_left_of_coprime {m n : ℕ} (hcop : m.Coprime n)
    {x y : ℤ[i]} (hx : x.norm = m) (hy : y.norm = n) :
    Associated (EuclideanDomain.gcd (x * y) (m : ℤ[i])) x := by
  have hdvd1 : x ∣ EuclideanDomain.gcd (x * y) (m : ℤ[i]) := by
    refine EuclideanDomain.dvd_gcd (dvd_mul_right x y) ?_
    refine ⟨star x, ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj, hx]
    simp
  have hdvd2 : EuclideanDomain.gcd (x * y) (m : ℤ[i]) ∣ x := by
    have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := hcop.isCoprime
    rcases hcopZ with ⟨s, t, hst⟩
    have hstG : (s : ℤ[i]) * (m : ℤ[i]) + (t : ℤ[i]) * (n : ℤ[i]) = 1 := by
      have hcast : ((s * (m : ℤ) + t * (n : ℤ) : ℤ) : ℤ[i]) = (1 : ℤ[i]) := by
        rw [hst]; simp
      simpa using hcast
    have hn_eq : (n : ℤ[i]) = y * star y := by
      rw [← Zsqrtd.norm_eq_mul_conj, hy]; simp
    have hx_eq : x = (s : ℤ[i]) * x * (m : ℤ[i]) + (t : ℤ[i]) * (x * y) * star y := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * ((s : ℤ[i]) * (m : ℤ[i]) + (t : ℤ[i]) * (n : ℤ[i])) := by rw [hstG]
        _ = (s : ℤ[i]) * x * (m : ℤ[i]) + (t : ℤ[i]) * (x * y) * star y := by rw [hn_eq]; ring
    conv_rhs => rw [hx_eq]
    exact dvd_add
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _) _)
  exact associated_of_dvd_dvd hdvd2 hdvd1

private lemma gcd_norm_eq_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    {z : ℤ[i]} (hz : z.norm = (m * n : ℕ)) :
    (EuclideanDomain.gcd z (m : ℤ[i])).norm = m := by
  set g := EuclideanDomain.gcd z (m : ℤ[i])
  have hg_dvd_z : g ∣ z := EuclideanDomain.gcd_dvd_left z (m : ℤ[i])
  have hg_dvd_m : g ∣ (m : ℤ[i]) := EuclideanDomain.gcd_dvd_right z (m : ℤ[i])
  rcases hg_dvd_z with ⟨v, hv⟩
  have hg_ne : g ≠ 0 := by
    intro h0
    have : z.norm = 0 := by rw [hv, h0, zero_mul]; rfl
    rw [hz] at this
    have : m * n = 0 := by exact_mod_cast this
    exact (Nat.mul_pos hm hn).ne' this
  have hgn_pos : 0 < g.norm.natAbs := by
    have hpos := GaussianInt.norm_pos.mpr hg_ne
    omega
  have hgn_dvd_mn : g.norm.natAbs ∣ m * n := by
    have h := norm_dvd_of_dvd (show g ∣ z from ⟨v, hv⟩)
    rw [hz, Int.natAbs_natCast] at h
    exact h
  have hgn_dvd_mm : g.norm.natAbs ∣ m * m := by
    have h := norm_dvd_of_dvd hg_dvd_m
    rw [Zsqrtd.norm_natCast] at h
    have hcast : ((m : ℤ) * (m : ℤ)).natAbs = m * m := by
      rw [Int.natAbs_mul]; simp
    rwa [hcast] at h
  have hgn_dvd_m : g.norm.natAbs ∣ m := by
    have h1 : g.norm.natAbs ∣ Nat.gcd (m * n) (m * m) := Nat.dvd_gcd hgn_dvd_mn hgn_dvd_mm
    rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one] at h1
    exact h1
  rcases hgn_dvd_m with ⟨k, hk⟩
  -- Show `k = 1` using Bézout's identity for `g = gcd z m`.
  have hm_eq : (m : ℤ[i]) = g * (star g * (k : ℤ[i])) := by
    have hgn_cast : (g.norm.natAbs : ℤ[i]) = g * star g := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← GaussianInt.abs_natCast_norm g]
      simp
    calc (m : ℤ[i]) = ((g.norm.natAbs * k : ℕ) : ℤ[i]) := by rw [hk]
      _ = (g.norm.natAbs : ℤ[i]) * (k : ℤ[i]) := by push_cast; rfl
      _ = g * (star g * (k : ℤ[i])) := by rw [hgn_cast, mul_assoc]
  have hbez := EuclideanDomain.gcd_eq_gcd_ab z (m : ℤ[i])
  change g = z * EuclideanDomain.gcdA z (m : ℤ[i]) +
      (m : ℤ[i]) * EuclideanDomain.gcdB z (m : ℤ[i]) at hbez
  have hbez' : g * 1 =
      g * (v * EuclideanDomain.gcdA z (m : ℤ[i]) +
        (k : ℤ[i]) * (star g * EuclideanDomain.gcdB z (m : ℤ[i]))) := by
    calc g * 1 = g := mul_one g
      _ = z * EuclideanDomain.gcdA z (m : ℤ[i]) +
            (m : ℤ[i]) * EuclideanDomain.gcdB z (m : ℤ[i]) := hbez
      _ = (g * v) * EuclideanDomain.gcdA z (m : ℤ[i]) +
            (g * (star g * (k : ℤ[i]))) * EuclideanDomain.gcdB z (m : ℤ[i]) := by
            rw [← hv, ← hm_eq]
      _ = g * (v * EuclideanDomain.gcdA z (m : ℤ[i]) +
            (k : ℤ[i]) * (star g * EuclideanDomain.gcdB z (m : ℤ[i]))) := by ring
  have h1 : v * EuclideanDomain.gcdA z (m : ℤ[i]) +
      (k : ℤ[i]) * (star g * EuclideanDomain.gcdB z (m : ℤ[i])) = 1 :=
    (mul_left_cancel₀ hg_ne hbez').symm
  have hcop_v : IsCoprime v (k : ℤ[i]) :=
    ⟨EuclideanDomain.gcdA z (m : ℤ[i]), star g * EuclideanDomain.gcdB z (m : ℤ[i]),
      by linear_combination h1⟩
  have hcop_sv : IsCoprime (star v) (k : ℤ[i]) := by
    have h1s := congr_arg star h1
    simp only [star_add, star_mul, star_one, star_natCast_gaussianInt] at h1s
    exact ⟨star (EuclideanDomain.gcdA z (m : ℤ[i])),
      star (EuclideanDomain.gcdB z (m : ℤ[i])) * star (star g), by linear_combination h1s⟩
  have hcop_norm : IsCoprime (v * star v) (k : ℤ[i]) := hcop_v.mul_left hcop_sv
  have hv_norm : v.norm = (k * n : ℕ) := by
    have hmul : g.norm * v.norm = g.norm * ((k * n : ℕ) : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hv, hz]
      have hgn : (g.norm.natAbs : ℤ) = g.norm := GaussianInt.abs_natCast_norm g
      calc ((m * n : ℕ) : ℤ) = ((g.norm.natAbs * k * n : ℕ) : ℤ) := by rw [hk]
        _ = (g.norm.natAbs : ℤ) * ((k * n : ℕ) : ℤ) := by push_cast; ring
        _ = g.norm * ((k * n : ℕ) : ℤ) := by rw [hgn]
    have hgn_ne : g.norm ≠ 0 := (GaussianInt.norm_pos.mpr hg_ne).ne'
    exact mul_left_cancel₀ hgn_ne hmul
  have hk_dvd : (k : ℤ[i]) ∣ v * star v := by
    refine ⟨(n : ℤ[i]), ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj, hv_norm]
    push_cast; rfl
  have hk_unit : IsUnit (k : ℤ[i]) := by
    rcases hcop_norm with ⟨r, s, hrs⟩
    rcases hk_dvd with ⟨t, ht⟩
    rw [ht] at hrs
    exact isUnit_iff_exists_inv.mpr ⟨r * t + s, by linear_combination hrs⟩
  have hk_eq_one : k = 1 := by
    rw [← Zsqrtd.norm_eq_one_iff, Zsqrtd.norm_natCast] at hk_unit
    have : k * k = 1 := by
      rw [Int.natAbs_mul] at hk_unit
      simpa using hk_unit
    exact (mul_eq_one.mp this).1
  rw [hk_eq_one, mul_one] at hk
  rw [← GaussianInt.abs_natCast_norm g, ← hk]

private lemma a_mul {m n : ℕ} (hcop : m.Coprime n) : a (m * n) = a m * a n := by
  by_cases hm : m = 0
  · subst hm; simp [a_zero]
  by_cases hn : n = 0
  · subst hn; simp [a_zero]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  unfold a
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun (xy : ℤ[i] × ℤ[i]) _ => fq (xy.1 * xy.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, mem_FQSet] at hxy ⊢
    have hx_ne : x ≠ 0 := by
      intro h0; have : x.re = 0 := by simp [h0]
      linarith [hxy.1.1.1]
    have hy_ne : y ≠ 0 := by
      intro h0; have : y.re = 0 := by simp [h0]
      linarith [hxy.2.1.1]
    refine ⟨isFirstQuad_fq (mul_ne_zero hx_ne hy_ne), ?_⟩
    rw [norm_fq, Zsqrtd.norm_mul, hxy.1.2, hxy.2.2]
    push_cast; rfl
  · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    simp only [Finset.mem_product, mem_FQSet] at h1 h2
    have hassoc12 : Associated (x₁ * y₁) (x₂ * y₂) :=
      (associated_fq _).symm.trans (by rw [heq]; exact associated_fq _)
    have hgcd1 : Associated (EuclideanDomain.gcd (x₁ * y₁) (m : ℤ[i])) x₁ :=
      gcd_mul_eq_left_of_coprime hcop h1.1.2 h1.2.2
    have hgcd2 : Associated (EuclideanDomain.gcd (x₂ * y₂) (m : ℤ[i])) x₂ :=
      gcd_mul_eq_left_of_coprime hcop h2.1.2 h2.2.2
    have hgcd_assoc : Associated (EuclideanDomain.gcd (x₁ * y₁) (m : ℤ[i]))
        (EuclideanDomain.gcd (x₂ * y₂) (m : ℤ[i])) := by
      refine associated_of_dvd_dvd ?_ ?_
      · exact EuclideanDomain.dvd_gcd
          ((EuclideanDomain.gcd_dvd_left _ _).trans hassoc12.dvd)
          (EuclideanDomain.gcd_dvd_right _ _)
      · exact EuclideanDomain.dvd_gcd
          ((EuclideanDomain.gcd_dvd_left _ _).trans hassoc12.symm.dvd)
          (EuclideanDomain.gcd_dvd_right _ _)
    have hx_eq : x₁ = x₂ :=
      eq_of_isFirstQuad_of_associated h1.1.1 h2.1.1 (hgcd1.symm.trans (hgcd_assoc.trans hgcd2))
    subst hx_eq
    have hx_ne : x₁ ≠ 0 := by
      intro h0; have : x₁.re = 0 := by simp [h0]
      linarith [h1.1.1.1]
    have hy_assoc : Associated y₁ y₂ := by
      rcases hassoc12 with ⟨u, hu⟩
      refine ⟨u, mul_left_cancel₀ hx_ne ?_⟩
      calc x₁ * (y₁ * (u : ℤ[i])) = (x₁ * y₁) * (u : ℤ[i]) := by ring
        _ = x₁ * y₂ := hu
    exact Prod.ext rfl (eq_of_isFirstQuad_of_associated h1.2.1 h2.2.1 hy_assoc)
  · intro z hz
    rw [mem_FQSet] at hz
    set g := EuclideanDomain.gcd z (m : ℤ[i])
    have hgn : g.norm = m := gcd_norm_eq_of_coprime hm_pos hn_pos hcop hz.2
    rcases EuclideanDomain.gcd_dvd_left z (m : ℤ[i]) with ⟨v, hv⟩
    change z = g * v at hv
    have hvn : v.norm = n := by
      have hmul : (m : ℤ) * v.norm = (m : ℤ) * (n : ℤ) := by
        calc (m : ℤ) * v.norm = g.norm * v.norm := by rw [hgn]
          _ = (g * v).norm := (Zsqrtd.norm_mul g v).symm
          _ = z.norm := by rw [← hv]
          _ = (m : ℤ) * (n : ℤ) := by rw [hz.2]; push_cast; rfl
      exact mul_left_cancel₀ (by positivity) hmul
    have hg_ne : g ≠ 0 := by
      intro h0
      have : (m : ℤ) = 0 := by rw [← hgn, h0]; rfl
      omega
    have hv_ne : v ≠ 0 := by
      intro h0
      have : (n : ℤ) = 0 := by rw [← hvn, h0]; rfl
      omega
    refine ⟨(fq g, fq v), ?_, ?_⟩
    · simp only [Finset.mem_product, mem_FQSet]
      exact ⟨⟨isFirstQuad_fq hg_ne, by rw [norm_fq, hgn]⟩,
             ⟨isFirstQuad_fq hv_ne, by rw [norm_fq, hvn]⟩⟩
    · have hassoc : Associated (fq g * fq v) z := by
        rw [hv]
        exact (associated_fq g).mul_mul (associated_fq v)
      rw [fq_eq_of_associated hassoc, fq_eq_self_of_isFirstQuad hz.1]

/- ### Prime power values of `a` -/

private lemma a_two_pow (e : ℕ) : a (2 ^ e) = 1 := by
  induction e with
  | zero => simpa using a_one
  | succ e ih =>
    suffices hstep : a (2 ^ (e + 1)) = a (2 ^ e) by rw [hstep, ih]
    unfold a
    let pi2 : ℤ[i] := ⟨1, 1⟩
    have hpi2_norm : pi2.norm = 2 := by decide
    have hpi2_ne : pi2 ≠ 0 := by decide
    symm
    refine Finset.card_bij (fun w _ => fq (pi2 * w)) ?_ ?_ ?_
    · intro w hw
      rw [mem_FQSet] at hw ⊢
      have hw_ne : w ≠ 0 := by
        intro h0; have : w.re = 0 := by simp [h0]
        linarith [hw.1.1]
      refine ⟨isFirstQuad_fq (mul_ne_zero hpi2_ne hw_ne), ?_⟩
      rw [norm_fq, Zsqrtd.norm_mul, hpi2_norm, hw.2]
      push_cast; ring
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [mem_FQSet] at hw₁ hw₂
      have hassoc : Associated (pi2 * w₁) (pi2 * w₂) :=
        (associated_fq _).symm.trans (by rw [heq]; exact associated_fq _)
      have hw_assoc : Associated w₁ w₂ := by
        rcases hassoc with ⟨u, hu⟩
        refine ⟨u, mul_left_cancel₀ hpi2_ne ?_⟩
        calc pi2 * (w₁ * (u : ℤ[i])) = (pi2 * w₁) * (u : ℤ[i]) := by ring
          _ = pi2 * w₂ := hu
      exact eq_of_isFirstQuad_of_associated hw₁.1 hw₂.1 hw_assoc
    · intro z hz
      rw [mem_FQSet] at hz
      have hsq : z.re ^ 2 + z.im ^ 2 = (2 ^ (e + 1) : ℤ) := by
        rw [← norm_def', hz.2]; push_cast; rfl
      have heven : (z.re + z.im) % 2 = 0 := by
        have h2dvd : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by
          rw [hsq, pow_succ]
          omega
        have : (z.re + z.im) ^ 2 = z.re ^ 2 + z.im ^ 2 + 2 * (z.re * z.im) := by ring
        have hsq_mod : ((z.re + z.im) ^ 2) % 2 = 0 := by omega
        have hrem : (z.re + z.im) % 2 = 0 ∨ (z.re + z.im) % 2 = 1 := by omega
        rcases hrem with h0 | h1
        · exact h0
        · exfalso
          have : ((z.re + z.im) ^ 2) % 2 = 1 := by
            rw [sq, Int.mul_emod, h1]; norm_num
          omega
      have hdiff_even : (z.im - z.re) % 2 = 0 := by omega
      let w : ℤ[i] := ⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩
      have hmul : pi2 * w = z := by
        ext <;> simp [pi2, w] <;> omega
      have hw_norm : w.norm = (2 ^ e : ℕ) := by
        have h1 : 2 * w.norm = 2 * ((2 ^ e : ℕ) : ℤ) := by
          calc 2 * w.norm = pi2.norm * w.norm := by rw [hpi2_norm]
            _ = (pi2 * w).norm := (Zsqrtd.norm_mul pi2 w).symm
            _ = z.norm := by rw [hmul]
            _ = 2 * ((2 ^ e : ℕ) : ℤ) := by rw [hz.2]; push_cast; ring
        exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h1
      have hw_ne : w ≠ 0 := by
        intro h0
        have hzero : ((2 ^ e : ℕ) : ℤ) = 0 := by rw [← hw_norm, h0]; rfl
        have hpos : (0 : ℤ) < ((2 ^ e : ℕ) : ℤ) := by positivity
        linarith
      refine ⟨fq w, mem_FQSet.mpr ⟨isFirstQuad_fq hw_ne, by rw [norm_fq, hw_norm]⟩, ?_⟩
      have hassoc : Associated (pi2 * fq w) z := by
        rw [← hmul]
        exact (Associated.refl pi2).mul_mul (associated_fq w)
      rw [fq_eq_of_associated hassoc, fq_eq_self_of_isFirstQuad hz.1]

private lemma a_prime_pow_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (e : ℕ) :
    a (p ^ e) = if e % 2 = 0 then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_prime : Prime (p : ℤ[i]) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  induction e using Nat.strongRecOn with
  | ind e ih =>
    match e with
    | 0 => simpa using a_one
    | 1 =>
      simp only [pow_one, Nat.one_mod, one_ne_zero, ↓reduceIte]
      rw [a, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_FQSet] at hz
      have hsq : z.re ^ 2 + z.im ^ 2 = (p : ℤ) := by rw [← norm_def', hz.2]
      have hmod : (z.re ^ 2 + z.im ^ 2) % 4 = 3 := by
        rw [hsq]; exact_mod_cast hp3
      have hre_mod : (z.re ^ 2) % 4 = 0 ∨ (z.re ^ 2) % 4 = 1 := by
        have h : z.re % 4 = 0 ∨ z.re % 4 = 1 ∨ z.re % 4 = 2 ∨ z.re % 4 = 3 := by omega
        rcases h with h | h | h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
      have him_mod : (z.im ^ 2) % 4 = 0 ∨ (z.im ^ 2) % 4 = 1 := by
        have h : z.im % 4 = 0 ∨ z.im % 4 = 1 ∨ z.im % 4 = 2 ∨ z.im % 4 = 3 := by omega
        rcases h with h | h | h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
      omega
    | e + 2 =>
      have hstep : a (p ^ (e + 2)) = a (p ^ e) := by
        unfold a
        symm
        refine Finset.card_bij (fun w _ => (p : ℤ[i]) * w) ?_ ?_ ?_
        · intro w hw
          rw [mem_FQSet] at hw ⊢
          have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · show 0 < ((p : ℤ[i]) * w).re
            simpa using mul_pos hp_pos hw.1.1
          · show 0 ≤ ((p : ℤ[i]) * w).im
            simpa using mul_nonneg (le_of_lt hp_pos) hw.1.2
          · rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hw.2]
            push_cast; ring
        · intro w₁ _ w₂ _ heq
          have hp_ne : (p : ℤ[i]) ≠ 0 := by
            intro h0
            have : (p : ℤ) = 0 := by simpa using congr_arg Zsqrtd.re h0
            exact hp.ne_zero (by exact_mod_cast this)
          exact mul_left_cancel₀ hp_ne heq
        · intro z hz
          rw [mem_FQSet] at hz
          have hp_dvd_norm : (p : ℤ[i]) ∣ z * star z := by
            rw [← Zsqrtd.norm_eq_mul_conj, hz.2]
            refine ⟨(p ^ (e + 1) : ℤ[i]), ?_⟩
            push_cast; ring
          have hp_dvd_z : (p : ℤ[i]) ∣ z := by
            rcases hp_prime.dvd_or_dvd hp_dvd_norm with h | h
            · exact h
            · rcases h with ⟨c, hc⟩
              refine ⟨star c, ?_⟩
              have hcs := congr_arg star hc
              simpa [star_mul, star_natCast_gaussianInt, mul_comm] using hcs
          rcases hp_dvd_z with ⟨w, hw⟩
          have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
          have hw_fq : IsFirstQuad w := by
            have hre : z.re = (p : ℤ) * w.re := by
              have := congr_arg Zsqrtd.re hw
              simpa using this
            have him : z.im = (p : ℤ) * w.im := by
              have := congr_arg Zsqrtd.im hw
              simpa using this
            exact ⟨by nlinarith [hz.1.1], by nlinarith [hz.1.2]⟩
          have hw_norm : w.norm = (p ^ e : ℕ) := by
            have h1 : (p : ℤ) * (p : ℤ) * w.norm = (p : ℤ) * (p : ℤ) * ((p ^ e : ℕ) : ℤ) := by
              calc (p : ℤ) * (p : ℤ) * w.norm
                  = (p : ℤ[i]).norm * w.norm := by rw [Zsqrtd.norm_natCast]
                _ = ((p : ℤ[i]) * w).norm := (Zsqrtd.norm_mul _ _).symm
                _ = z.norm := by rw [← hw]
                _ = (p : ℤ) * (p : ℤ) * ((p ^ e : ℕ) : ℤ) := by rw [hz.2]; push_cast; ring
            exact mul_left_cancel₀ (by positivity) h1
          exact ⟨w, mem_FQSet.mpr ⟨hw_fq, hw_norm⟩, hw.symm⟩
      rw [hstep, ih e (by omega)]
      have : (e + 2) % 2 = e % 2 := by omega
      rw [this]

private lemma prime_of_norm_natAbs_prime {q : ℤ[i]} (h : q.norm.natAbs.Prime) : Prime q := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    rw [← Zsqrtd.norm_eq_one_iff] at hu
    exact h.ne_one hu
  · intro c d hcd
    have hmul : c.norm.natAbs * d.norm.natAbs = q.norm.natAbs := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hcd]
    rcases (Nat.dvd_prime h).mp ⟨d.norm.natAbs, hmul.symm⟩ with hc1 | hcp
    · left; exact Zsqrtd.norm_eq_one_iff.mp hc1
    · right
      have hd1 : d.norm.natAbs = 1 := by
        rw [hcp] at hmul
        exact mul_left_cancel₀ h.ne_zero (by simpa using hmul)
      exact Zsqrtd.norm_eq_one_iff.mp hd1

private lemma a_prime_pow_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (e : ℕ) :
    a (p ^ e) = e + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let q : ℤ[i] := ⟨(u : ℤ), (v : ℤ)⟩
  let q' : ℤ[i] := star q
  have hq_norm : q.norm = p := by
    rw [norm_def']; simp only [q]; exact_mod_cast huv
  have hq'_norm : q'.norm = p := by
    rw [norm_def']; simp only [q', q, Zsqrtd.star_mk, neg_sq]; exact_mod_cast huv
  have hq_mul_q' : q * q' = (p : ℤ[i]) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hq_norm]; simp
  have hq_prime : Prime q := prime_of_norm_natAbs_prime (by rw [hq_norm]; simpa using hp)
  have hq_ne : q ≠ 0 := hq_prime.ne_zero
  have hq'_ne : q' ≠ 0 := by
    intro h0
    have : (p : ℤ) = 0 := by rw [← hq'_norm, h0]; rfl
    exact hp.ne_zero (by exact_mod_cast this)
  have hnot_assoc : ¬ Associated q q' := by
    rintro ⟨w, hw⟩
    have hmem : (w : ℤ[i]) ∈ unitSet := (mem_unitSet_iff_isUnit (w : ℤ[i])).mpr w.isUnit
    simp only [unitSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1 | h1
    · have him : (v : ℤ) = -(v : ℤ) := by
        have := congr_arg Zsqrtd.im hw; simpa [h1, q, q'] using this
      have hv0 : v = 0 := by omega
      rw [hv0, zero_pow two_ne_zero, add_zero] at huv
      have hu1 : u = 1 ∨ u = p := (Nat.dvd_prime hp).mp ⟨u, by rw [← huv, sq]⟩
      rcases hu1 with rfl | rfl
      · norm_num at huv; exact hp.ne_one huv.symm
      · nlinarith [hp.two_le]
    · have hre : -(u : ℤ) = (u : ℤ) := by
        have := congr_arg Zsqrtd.re hw; simpa [h1, q, q'] using this
      have hu0 : u = 0 := by omega
      rw [hu0, zero_pow two_ne_zero, zero_add] at huv
      have hv1 : v = 1 ∨ v = p := (Nat.dvd_prime hp).mp ⟨v, by rw [← huv, sq]⟩
      rcases hv1 with rfl | rfl
      · norm_num at huv; exact hp.ne_one huv.symm
      · nlinarith [hp.two_le]
    · have hre : -(v : ℤ) = (u : ℤ) := by
        have := congr_arg Zsqrtd.re hw; simpa [h1, iG, q, q'] using this
      have hu0 : u = 0 := by omega
      have hv0 : v = 0 := by omega
      rw [hu0, hv0] at huv
      norm_num at huv
      exact hp.ne_zero huv.symm
    · have hre : (v : ℤ) = (u : ℤ) := by
        have := congr_arg Zsqrtd.re hw; simpa [h1, iG, q, q'] using this
      have huv_eq : v = u := by omega
      rw [huv_eq] at huv
      have h2dvd : 2 ∣ p := ⟨u ^ 2, by linarith⟩
      have hp2 : p = 2 := ((Nat.dvd_prime hp).mp h2dvd).resolve_left (by decide) |>.symm
      omega
  have hnot_dvd : ¬ q ∣ q' := by
    rintro ⟨c, hc⟩
    apply hnot_assoc
    have hc_norm : c.norm.natAbs = 1 := by
      have hmul : q.norm.natAbs * c.norm.natAbs = q'.norm.natAbs := by
        rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hc]
      rw [hq_norm, hq'_norm] at hmul
      simp only [Int.natAbs_natCast] at hmul
      exact mul_left_cancel₀ hp.ne_zero (by simpa using hmul)
    rcases Zsqrtd.norm_eq_one_iff.mp hc_norm with ⟨u0, hu0⟩
    exact ⟨u0, by rw [hu0, hc]⟩
  -- Surjectivity by induction on `k`: every `z` of norm `p ^ k` is associated to `q ^ j * q' ^ (k - j)`.
  have hsurj : ∀ k (z : ℤ[i]), z.norm = (p ^ k : ℕ) →
      ∃ j ≤ k, Associated z (q ^ j * q' ^ (k - j)) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have hzu : IsUnit z := Zsqrtd.norm_eq_one_iff.mp (by rw [hz]; rfl)
      rcases hzu with ⟨u0, hu0⟩
      refine ⟨0, le_rfl, ⟨u0⁻¹, ?_⟩⟩
      simp [← hu0]
    | succ k ih =>
      intro z hz
      have hq_dvd_mul : q ∣ z * star z := by
        rw [← Zsqrtd.norm_eq_mul_conj, hz]
        have h1 : (p : ℤ[i]) ∣ ((p ^ (k + 1) : ℕ) : ℤ[i]) := by
          refine ⟨(p ^ k : ℤ[i]), ?_⟩
          push_cast; ring
        exact (dvd_mul_right q q').trans (by rwa [hq_mul_q'])
      rcases hq_prime.dvd_or_dvd hq_dvd_mul with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hw_norm : w.norm = (p ^ k : ℕ) := by
          have h1 : (p : ℤ) * w.norm = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            calc (p : ℤ) * w.norm = q.norm * w.norm := by rw [hq_norm]
              _ = (q * w).norm := (Zsqrtd.norm_mul q w).symm
              _ = z.norm := by rw [← hw]
              _ = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by rw [hz]; push_cast; ring
          exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h1
        rcases ih w hw_norm with ⟨j, hj, hassoc⟩
        refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
        rw [hw, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
        exact (Associated.refl q).mul_mul hassoc
      · have hz_eq : z = q' * star w := by
          have h := congr_arg star hw
          simpa [q', star_mul, mul_comm] using h
        have hsw_norm : (star w).norm = (p ^ k : ℕ) := by
          have h1 : (p : ℤ) * (star w).norm = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            calc (p : ℤ) * (star w).norm = q'.norm * (star w).norm := by rw [hq'_norm]
              _ = (q' * star w).norm := (Zsqrtd.norm_mul q' (star w)).symm
              _ = z.norm := by rw [← hz_eq]
              _ = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by rw [hz]; push_cast; ring
          exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h1
        rcases ih (star w) hsw_norm with ⟨j, hj, hassoc⟩
        refine ⟨j, Nat.le_succ_of_le hj, ?_⟩
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hz_eq, hsub, pow_succ', mul_left_comm]
        exact (Associated.refl q').mul_mul hassoc
  -- Bijection between `Finset.range (e + 1)` and `FQSet (p ^ e)`.
  unfold a
  rw [← Finset.card_range (e + 1)]
  symm
  refine Finset.card_bij (fun j _ => fq (q ^ j * q' ^ (e - j))) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [mem_FQSet]
    have hnorm_pow : ∀ (x : ℤ[i]) (k : ℕ), (x ^ k).norm = x.norm ^ k := by
      intro x k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]
    refine ⟨isFirstQuad_fq (mul_ne_zero (pow_ne_zero j hq_ne) (pow_ne_zero (e - j) hq'_ne)), ?_⟩
    rw [norm_fq, Zsqrtd.norm_mul, hnorm_pow, hnorm_pow, hq_norm, hq'_norm]
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
    push_cast; rfl
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hassoc : Associated (q ^ j₁ * q' ^ (e - j₁)) (q ^ j₂ * q' ^ (e - j₂)) :=
      (associated_fq _).symm.trans (by rw [heq]; exact associated_fq _)
    by_contra hne
    have hlt_imp : ∀ x y, x < y → y ≤ e →
        Associated (q ^ x * q' ^ (e - x)) (q ^ y * q' ^ (e - y)) → False := by
      intro x y hxy hye hass
      have hsub1 : e - x = (y - x) + (e - y) := by omega
      have hsub2 : y = x + (y - x) := by omega
      rcases hass with ⟨u0, hu0⟩
      have hcancel : q' ^ (y - x) * (u0 : ℤ[i]) = q ^ (y - x) := by
        have h1 : (q ^ x * q' ^ (e - y)) * (q' ^ (y - x) * (u0 : ℤ[i])) =
            (q ^ x * q' ^ (e - y)) * (q ^ (y - x)) := by
          calc (q ^ x * q' ^ (e - y)) * (q' ^ (y - x) * (u0 : ℤ[i]))
              = (q ^ x * q' ^ ((y - x) + (e - y))) * (u0 : ℤ[i]) := by rw [pow_add]; ring
            _ = (q ^ x * q' ^ (e - x)) * (u0 : ℤ[i]) := by rw [← hsub1]
            _ = q ^ y * q' ^ (e - y) := hu0
            _ = q ^ (x + (y - x)) * q' ^ (e - y) := by rw [← hsub2]
            _ = (q ^ x * q' ^ (e - y)) * q ^ (y - x) := by rw [pow_add]; ring
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hq_ne) (pow_ne_zero _ hq'_ne)) h1
      have hq_dvd_pow : q ∣ q' ^ (y - x) := by
        have h1 : q ∣ q ^ (y - x) := dvd_pow_self q (by omega)
        rw [← hcancel] at h1
        rcases h1 with ⟨c, hc⟩
        refine ⟨c * (u0⁻¹ : ℤ[i]ˣ), ?_⟩
        have h2 := congr_arg (· * ((u0⁻¹ : ℤ[i]ˣ) : ℤ[i])) hc
        simpa [mul_assoc] using h2
      exact hnot_dvd (hq_prime.dvd_of_dvd_pow hq_dvd_pow)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_imp j₁ j₂ hlt (Nat.lt_succ_iff.mp hj₂) hassoc
    · exact hlt_imp j₂ j₁ hgt (Nat.lt_succ_iff.mp hj₁) hassoc.symm
  · intro z hz
    rw [mem_FQSet] at hz
    rcases hsurj e z hz.2 with ⟨j, hj, hassoc⟩
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    rw [fq_eq_of_associated hassoc.symm, fq_eq_self_of_isFirstQuad hz.1]

/- ### The Dirichlet character `χ4` and divisor sum `b` -/

/-- The non-principal Dirichlet character modulo 4. -/
private def χ4 (d : ℕ) : ℤ :=
  if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

private lemma χ4_one : χ4 1 = 1 := rfl
private lemma χ4_two : χ4 2 = 0 := rfl

private lemma χ4_mul (x y : ℕ) : χ4 (x * y) = χ4 x * χ4 y := by
  unfold χ4
  rw [Nat.mul_mod]
  have hx : x % 4 < 4 := Nat.mod_lt x (by decide)
  have hy : y % 4 < 4 := Nat.mod_lt y (by decide)
  interval_cases (x % 4) <;> interval_cases (y % 4) <;> decide

private lemma χ4_pow (p k : ℕ) : χ4 (p ^ k) = (χ4 p) ^ k := by
  induction k with
  | zero => simp [χ4_one]
  | succ k ih => rw [pow_succ, pow_succ, χ4_mul, ih]

/-- The divisor sum `b(k) = ∑_{d ∣ k} χ4(d)`. -/
private def b (k : ℕ) : ℤ := ∑ d ∈ k.divisors, χ4 d

private lemma b_one : b 1 = 1 := by
  simp [b, χ4_one]

private lemma b_mul {m n : ℕ} (hcop : m.Coprime n) : b (m * n) = b m * b n := by
  unfold b
  rw [hcop.divisors_mul, Finset.sum_map]
  change ∑ x ∈ (m.divisors ×ˢ n.divisors).attach, χ4 (x.1.1 * x.1.2) = _
  rw [Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p => χ4 (p.1 * p.2))]
  simp only [χ4_mul]
  rw [Finset.sum_product, ← Finset.sum_mul_sum]

private lemma b_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    b (p ^ e) = ∑ i ∈ Finset.range (e + 1), (χ4 p) ^ i := by
  unfold b
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [χ4_pow]

private lemma a_eq_b_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (a (p ^ e) : ℤ) = b (p ^ e) := by
  rw [b_prime_pow hp]
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [a_two_pow, χ4_two]
    rw [Finset.sum_range_succ']
    simp
  · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hp1 | hp3
    · rw [a_prime_pow_mod_four_eq_one hp hp1]
      have hχ : χ4 p = 1 := by simp [χ4, hp1]
      simp [hχ]
    · rw [a_prime_pow_mod_four_eq_three hp hp3]
      have hχ : χ4 p = -1 := by simp [χ4, hp3]
      rw [hχ]
      clear hχ hp3 hodd hp
      induction e with
      | zero => simp
      | succ e ih =>
        rw [Finset.sum_range_succ, ← ih]
        rcases Nat.even_or_odd e with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have h1 : (t + t) % 2 = 0 := by omega
          have h2 : (t + t + 1) % 2 = 1 := by omega
          have hpow : (-1 : ℤ) ^ (t + t + 1) = -1 := by
            rw [show t + t + 1 = 2 * t + 1 by omega, pow_succ, pow_mul]
            norm_num
          simp [h1, h2, hpow]
        · have h1 : (2 * t + 1) % 2 = 1 := by omega
          have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
          have hpow : (-1 : ℤ) ^ (2 * t + 1 + 1) = 1 := by
            rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]
            norm_num
          simp [h1, h2, hpow]

/-- **Jacobi's Two-Square Theorem** (in first-quadrant form):
for every `k ≥ 1`, `a(k) = ∑_{d ∣ k} χ4(d)`. -/
private lemma a_eq_b {k : ℕ} (hk : 1 ≤ k) : (a k : ℤ) = b k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp [a_one, b_one]
    · have hk_gt : 1 < k := by omega
      let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ k := Nat.minFac_dvd k
      let e := k.factorization p
      have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) hp_dvd
      have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
      let m := k / p ^ e
      have hkm : p ^ e * m = k := Nat.mul_div_cancel' hpe_dvd
      have hcop : (p ^ e).Coprime m := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp (by omega)
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hkm; omega
        · exact hpos
      have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < k := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt hm_pos
          _ = k := hkm
      rw [← hkm, a_mul hcop, Nat.cast_mul, a_eq_b_prime_pow hp e, ih m hm_lt hm_pos, ← b_mul hcop]

/- ### Double-sum swap and the exact floor formula -/

private lemma card_Icc_filter_dvd (M d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card = M / d := by
  have hcard : (Finset.Icc 1 (M / d)).card = M / d := by simp
  rw [← hcard]
  symm
  refine Finset.card_bij (fun t _ => d * t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d t⟩
    · exact Nat.mul_pos hd ht.1
    · exact (Nat.le_div_iff_mul_le hd).mp ht.2 |> fun h => by rwa [mul_comm] at h
  · intro t₁ _ t₂ _ heq
    exact mul_left_cancel₀ (by omega) heq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk.2 with ⟨t, rfl⟩
    refine ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra ht0
      push Not at ht0
      have ht : t = 0 := by omega
      rw [ht, mul_zero] at hk
      omega
    · rw [Nat.le_div_iff_mul_le hd, mul_comm]
      exact hk.1.2

private lemma sum_Icc_b_eq (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, b k = ∑ d ∈ Finset.Icc 1 M, χ4 d * ((M / d : ℕ) : ℤ) := by
  have hinner : ∀ k ∈ Finset.Icc 1 M,
      b k = ∑ d ∈ Finset.Icc 1 M, if d ∣ k then χ4 d else 0 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    unfold b
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, hkne⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos hdvd hk.1, le_trans (Nat.le_of_dvd hk.1 hdvd) hk.2⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Icc_filter_dvd M d hd.1, mul_comm]

private lemma sum_range_four_mul (f : ℕ → ℤ) (K : ℕ) :
    ∑ d ∈ Finset.range (4 * K), f d =
      ∑ i ∈ Finset.range K, (f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 4 * (K + 1) = 4 * K + 4 by ring]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_Icc_χ4_div_eq (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, χ4 d * ((M / d : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (M + 1),
        (((M / (4 * i + 1) : ℕ) : ℤ) - ((M / (4 * i + 3) : ℕ) : ℤ)) := by
  have hext : ∑ d ∈ Finset.Icc 1 M, χ4 d * ((M / d : ℕ) : ℤ) =
      ∑ d ∈ Finset.range (4 * (M + 1)), χ4 d * ((M / d : ℕ) : ℤ) := by
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      simp only [Finset.mem_range]
      omega
    · intro d hd hnot
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp [χ4]
      · have hgt : M < d := hnot hd_pos
        rw [Nat.div_eq_of_lt hgt]
        simp
  rw [hext, sum_range_four_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : χ4 (4 * i) = 0 := by unfold χ4; rw [show (4 * i) % 4 = 0 by omega]; rfl
  have h1 : χ4 (4 * i + 1) = 1 := by unfold χ4; rw [show (4 * i + 1) % 4 = 1 by omega]; rfl
  have h2 : χ4 (4 * i + 2) = 0 := by unfold χ4; rw [show (4 * i + 2) % 4 = 2 by omega]; rfl
  have h3 : χ4 (4 * i + 3) = -1 := by unfold χ4; rw [show (4 * i + 3) % 4 = 3 by omega]; rfl
  rw [h0, h1, h2, h3]
  ring

private lemma floor_div_natCast_eq (x : ℝ) (hx : 0 ≤ x) (q : ℕ) (hq : 0 < q) :
    ⌊x / (q : ℝ)⌋ = ((⌊x⌋₊ / q : ℕ) : ℤ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [← Int.natCast_floor_eq_floor (div_nonneg hx (le_of_lt hqR))]
  congr 1
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hq, Nat.le_floor_iff hx]
    have h1 : (⌊x / (q : ℝ)⌋₊ : ℝ) ≤ x / (q : ℝ) :=
      Nat.floor_le (div_nonneg hx (le_of_lt hqR))
    have h2 : (⌊x / (q : ℝ)⌋₊ : ℝ) * (q : ℝ) ≤ x := (le_div_iff₀ hqR).mp h1
    exact_mod_cast h2
  · rw [Nat.le_floor_iff (div_nonneg hx (le_of_lt hqR)), le_div_iff₀ hqR]
    have h1 : (⌊x⌋₊ / q) * q ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ q
    have h2 : ((⌊x⌋₊ / q * q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    push_cast at h2
    linarith

private lemma N_eq_one_add_sum_r2 (r : ℝ) (hr : 0 ≤ r) :
    GaussCircleProblem.N r = 1 + ∑ k ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (r2Finset k).card := by
  set M := ⌊r ^ 2⌋₊
  let F : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (M : ℤ))
  have hmemF : ∀ p : ℤ × ℤ, p ∈ F ↔ p ∈ latticeSet r := by
    intro ⟨m, n⟩
    rw [latticeSet, Set.mem_ofPred_eq, mem_closedBall_fin2_iff _ _ _ hr]
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hle_iff : m ^ 2 + n ^ 2 ≤ (M : ℤ) ↔ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ r ^ 2 := by
      have hnn : 0 ≤ m ^ 2 + n ^ 2 := by positivity
      have hnat : ((m ^ 2 + n ^ 2).natAbs : ℝ) = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
        push_cast; rfl
      rw [← hnat, ← Nat.le_floor_iff (sq_nonneg r)]
      change m ^ 2 + n ^ 2 ≤ (M : ℤ) ↔ (m ^ 2 + n ^ 2).natAbs ≤ M
      omega
    constructor
    · exact fun h => hle_iff.mp h.2
    · intro h
      have hM : m ^ 2 + n ^ 2 ≤ (M : ℤ) := hle_iff.mpr h
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hM⟩
      · nlinarith [sq_nonneg n, sq_nonneg (m + 1)]
      · nlinarith [sq_nonneg n, sq_nonneg (m - 1)]
      · nlinarith [sq_nonneg m, sq_nonneg (n + 1)]
      · nlinarith [sq_nonneg m, sq_nonneg (n - 1)]
  have hN_card : GaussCircleProblem.N r = F.card := by
    change (latticeSet r).ncard = F.card
    have hset : latticeSet r = (F : Set (ℤ × ℤ)) := by
      ext p; exact (hmemF p).symm
    rw [hset, Set.ncard_coe_finset]
  rw [hN_card]
  have hmaps : ∀ p ∈ F, (p.1 ^ 2 + p.2 ^ 2).natAbs ∈ Finset.range (M + 1) := by
    intro p hp
    simp only [F, Finset.mem_filter] at hp
    rw [Finset.mem_range]
    have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_range_succ']
  have hfiber0 : (F.filter (fun p => (p.1 ^ 2 + p.2 ^ 2).natAbs = 0)).card = 1 := by
    have h0 : F.filter (fun p => (p.1 ^ 2 + p.2 ^ 2).natAbs = 0) = {(0, 0)} := by
      ext ⟨m, n⟩
      simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨_, hzero⟩
        have hsum0 : m ^ 2 + n ^ 2 = 0 := by omega
        exact ⟨by nlinarith [sq_nonneg n], by nlinarith [sq_nonneg m]⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by simp⟩
    rw [h0, Finset.card_singleton]
  rw [hfiber0, add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ heq
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    ext ⟨m, n⟩
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_r2Finset]
    constructor
    · intro h
      have hnn : 0 ≤ m ^ 2 + n ^ 2 := by positivity
      omega
    · intro h
      have hleM : m ^ 2 + n ^ 2 ≤ (M : ℤ) := by omega
      refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hleM⟩, by omega⟩
      · nlinarith [sq_nonneg n, sq_nonneg (m + 1)]
      · nlinarith [sq_nonneg n, sq_nonneg (m - 1)]
      · nlinarith [sq_nonneg m, sq_nonneg (n + 1)]
      · nlinarith [sq_nonneg m, sq_nonneg (n - 1)]

end JacobiTwoSquares

/-- Jacobi's exact floor formula for the Gauss circle problem. -/
public theorem exact_form_floor_proof (r : ℝ) (hr : 0 ≤ r) :
    (GaussCircleProblem.N r : ℤ) =
      1 + 4 * ∑' (i : ℕ), (⌊r ^ 2 / (4 * (i : ℝ) + 1)⌋ - ⌊r ^ 2 / (4 * (i : ℝ) + 3)⌋) := by
  set M := ⌊r ^ 2⌋₊
  have h1 : (GaussCircleProblem.N r : ℤ) = 1 + 4 * ∑ k ∈ Finset.Icc 1 M, b k := by
    rw [N_eq_one_add_sum_r2 r hr]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [r2Finset_card_eq_four_mul_a hk.1]
    push_cast
    rw [a_eq_b hk.1]
  rw [h1, sum_Icc_b_eq, sum_Icc_χ4_div_eq]
  congr 2
  have hterm : ∀ i : ℕ,
      ⌊r ^ 2 / (4 * (i : ℝ) + 1)⌋ - ⌊r ^ 2 / (4 * (i : ℝ) + 3)⌋ =
        ((M / (4 * i + 1) : ℕ) : ℤ) - ((M / (4 * i + 3) : ℕ) : ℤ) := by
    intro i
    have hq1 : (4 * (i : ℝ) + 1) = ((4 * i + 1 : ℕ) : ℝ) := by push_cast; ring
    have hq3 : (4 * (i : ℝ) + 3) = ((4 * i + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hq1, hq3,
      floor_div_natCast_eq (r ^ 2) (sq_nonneg r) (4 * i + 1) (by omega),
      floor_div_natCast_eq (r ^ 2) (sq_nonneg r) (4 * i + 3) (by omega)]
  symm
  rw [tsum_eq_sum (s := Finset.range (M + 1))]
  · refine Finset.sum_congr rfl fun i _ => hterm i
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    rw [hterm i, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    simp

end GaussCircleProof
