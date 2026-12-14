/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.ModEq
public import MathlibExt.NumberTheory.QuadraticPackingPolynomials
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialsShearedCriterion
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialsStaircaseCongruence
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialRationalForm
public import MathlibExt.NumberTheory.QuadraticPackingPolynomialsQuadraticPackingPolynomialFirstStepValue

/-!
# Quadratic packing polynomials on sectors of `ℝ²`

Statements from Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on
Sectors of R^2*, INTEGERS 25 (2025), Article A81.

Throughout, the rational sector of slope `n / m` is taken with `m, n` positive and coprime,
the paper's standing convention (Theorem 2). The staircases `J_i`, their first heights
`ȳ_i`, the step difference `k` and the sheared polynomial
`P̂(x, y) = P(x + (m - 1) / n * y, y)` (the paper's `P ∘ M⁻¹`, Section 2) are as in the
paper. A statement about `P̂` on the sheared lattice `Î(n/m) = M(I(n/m))` is stated for `P`
on `I(n/m)`; the two are equivalent because `M` maps `I(n/m)` bijectively onto `Î(n/m)` and
each `J_i` onto `Ĵ_i`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Form of a quadratic packing polynomial on a sector (Gjaldbæk).** Let $\alpha > 0$ be a real
number and let $P$ be a quadratic packing polynomial on the lattice sector $I(\alpha)$. Then there
are integers $A, B, C, D, E, F$ with $A > 0$, $B^2 = AC$ and $\alpha = A/(1 - B)$ such that for
all real $x, y$
$$P(x, y) = \tfrac{A}{2} x(x - 1) + Bxy + \tfrac{C}{2} y(y - 1) + Dx + Ey + F.$$
In particular $\alpha$ is rational.

Source: Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on Sectors of
R^2*, INTEGERS 25 (2025), Article A81, Theorem 1 (`integers-2025-A81-thm-1`). -/
public theorem_wanted quadraticPackingPolynomial_sector_form {α : ℝ} (hα : 0 < α)
    {P : ℝ → ℝ → ℝ} (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P) :
    ∃ A B C D E F : ℤ,
      (∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y + (C : ℝ) / 2 * y * (y - 1) +
        D * x + E * y + F) ∧
      0 < A ∧ B ^ 2 = A * C ∧ α = (A : ℝ) / (1 - B)


end

end MetaMathlibExt
