# Gauss Circle Problem: Gauss's $O(r)$ Bound and Jacobi's Exact Floor Formula (Lean 4)

A standalone Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of two classical theorems from [`FormalConjectures/Wikipedia/GaussCircleProblem.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/GaussCircleProblem.lean):

1. **`GaussCircleProblem.error_le`** (Gauss): for sufficiently large $r$,
   $$|N(r) - \pi r^2| \le 2\sqrt{2}\pi r.$$
2. **`GaussCircleProblem.exact_form_floor`** (Jacobi, 1829): for every $r \ge 0$,
   $$N(r) = 1 + 4\sum_{i = 0}^{\infty}\left(\left\lfloor\frac{r^2}{4i + 1}\right\rfloor - \left\lfloor\frac{r^2}{4i + 3}\right\rfloor\right).$$

## Proof Overview

- **Part 1 (`error_le`)**: Assign each integer lattice point $(m, n)$ with $m^2 + n^2 \le r^2$ a half-open unit square centered at $m + ni \in \mathbb{C}$ of Lebesgue measure $1$. For $r \ge 1$, the union of these squares contains $\overline{B}(0, r - \sqrt{2}/2)$ and is contained in $\overline{B}(0, r + \sqrt{2}/2)$, giving $|E(r)| \le \sqrt{2}\pi r + \pi/2 \le 2\sqrt{2}\pi r$.
- **Part 2 (`exact_form_floor`)**: Prove Jacobi's two-square theorem $r_2(k) = 4\sum_{d \mid k} \chi_4(d)$ directly in `GaussianInt` via canonical first-quadrant associate representatives, multiplicativity via `EuclideanDomain.gcd`, and explicit prime-power evaluations ($p = 2$, $p \equiv 3 \pmod 4$, $p \equiv 1 \pmod 4$), then swap the divisor sum over $1 \le k \le \lfloor r^2 \rfloor$ and group by $d \bmod 4$.

## Verification

- `lake build`
- `lake env leanchecker Solution`
- Standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound` (zero `sorry`, zero `native_decide`).

## References

- G. H. Hardy, *Ramanujan: Twelve Lectures on Subjects Suggested by His Life and Work*, 3rd ed., Chelsea, 1959, p. 67.
- C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum*, Königsberg, 1829.

## License

Apache License 2.0. Statement definitions adapted from `google-deepmind/formal-conjectures` (Copyright The Formal Conjectures Authors).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
