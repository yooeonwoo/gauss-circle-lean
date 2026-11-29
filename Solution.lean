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
public import GaussCircle.Proof

@[expose] public section

open Filter
open scoped EuclideanGeometry Real Topology

namespace GaussCircleProblem

/-- Gauss's classical $O(r)$ error bound $|E(r)| \le 2\sqrt{2}\pi r$ for sufficiently large $r$. -/
theorem error_le : ∀ᶠ r in atTop, |E r| ≤ 2 * √2 * π * r :=
  GaussCircleProof.error_le_proof

/-- Jacobi's exact floor-sum formula for the lattice-point count $N(r)$. -/
theorem exact_form_floor (r : ℝ) (hr : 0 ≤ r) :
    N r = 1 + 4 * ∑' (i : ℕ), (⌊r ^ 2 / (4 * i + 1)⌋ - ⌊r ^ 2 / (4 * i + 3)⌋) :=
  GaussCircleProof.exact_form_floor_proof r hr

end GaussCircleProblem
