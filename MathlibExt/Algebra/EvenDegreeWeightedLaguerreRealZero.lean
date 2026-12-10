/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A quartic counterexample to the even-degree weighted Laguerre conjecture

The polynomial `x⁴ / 4 + x² / 2 + 1` is everywhere positive, and its weighted
Laguerre expression is `-x⁴ - 11 * x² - 4`, which is everywhere negative.

## References

* O. Katkova, M. Tyaglov, and A. Vishnyakova, *Some generalizations of the Hawaii conjecture
  and beyond*, Complex Anal. Oper. Theory 19 (2025), Proposition 2.11 and Section 3.
  <https://doi.org/10.1007/s11785-025-01664-z>

Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 12 (B. Shapiro). UnsolvedMath record UM-02200019
(`AMR-021-0019`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted

open Polynomial

/-- Shapiro's Conjecture 12, in even degree `k ≥ 4` (degree `2` fails trivially): the polynomial
`G₁ = (k - 1) (p')² - k p p''` and `p` together have a real zero, i.e. the numbers of real zeros
of `G₁` and of `p` (counted with multiplicity) have a positive sum. -/
def evenDegreeWeightedLaguerreRealZero : Prop :=
  ∀ p : ℝ[X], 4 ≤ p.natDegree → Even p.natDegree →
    0 < Multiset.card (((p.natDegree : ℝ) - 1) • derivative p ^ 2 -
        (p.natDegree : ℝ) • (p * derivative (derivative p))).roots + Multiset.card p.roots

/--
Resolved false: Katkova, Tyaglov and Vishnyakova show that `p(x) = x^{2n}/(2n) + x²/2 + 1` (`n ≥ 2`,
degree `2n`) has no real zeros and that `(2n - 1)(p′)² - 2n p p″` has no real zeros either; for `n =
2` this is `-x⁴ - 11x² - 4`. Source: B. Shapiro, Problems around polynomials: the good, the bad and
the ugly..., Arnold Math. J. 1 (2015), arXiv:1503.05295, Conjecture 12 (B. Shapiro); resolution: O.
Katkova, M. Tyaglov and A. Vishnyakova, Some generalizations of the Hawaii conjecture and beyond,
Complex Anal. Oper. Theory 19 (2025), DOI 10.1007/s11785-025-01664-z, arXiv:2406.00686, Proposition
2.11 and §3: for n ≥ 2, p_{2n}(x) = x^{2n}/(2n) + x²/2 + 1 has Z_R(p) = 0 and -2n
H_{(2n-1)/(2n)}[p](x) = x^{2n}(2n² - 5n + 3) + 2n(2n - 1)x^{2n-2} - (n - 1)x² + 2n has no real
zeros, so Z_R((2n - 1)(p′)² - 2n p p″) + Z_R(p) = 0 for every even degree 2n ≥ 4,
https://doi.org/10.1007/s11785-025-01664-z.
-/
public theorem evenDegreeWeightedLaguerreRealZero_refuted :
    ¬ evenDegreeWeightedLaguerreRealZero := by
  intro h
  let p : ℝ[X] := C (1 / 4) * X ^ 4 + (C (1 / 2) * X ^ 2 + C 1)
  have hpdeg : p.natDegree = 4 := by
    dsimp only [p]
    have hc2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hc4 : (1 / 4 : ℝ) ≠ 0 := by norm_num
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul hc4, natDegree_X_pow]
    · refine (natDegree_add_le _ _).trans_lt ?_
      norm_num [natDegree_C_mul hc2, natDegree_C_mul hc4]
  have hp' : derivative p = X ^ 3 + X := by
    simp only [p, derivative_add, derivative_C_mul, derivative_C, add_zero, derivative_X_pow,
      ← mul_assoc, ← C_mul]
    norm_num
  have hp'' : derivative (derivative p) = C 3 * X ^ 2 + 1 := by
    rw [hp']
    norm_num [derivative_add, derivative_X_pow, derivative_X]
  have hp : p.roots = 0 := by
    apply roots_eq_zero_iff_eq_zero_or_not_isRoot.mpr
    right
    intro x hx
    rw [IsRoot.def] at hx
    norm_num [p] at hx
    nlinarith only [hx, sq_nonneg x, sq_nonneg (x ^ 2)]
  have hg : (((p.natDegree : ℝ) - 1) • derivative p ^ 2 -
      (p.natDegree : ℝ) • (p * derivative (derivative p))).roots = 0 := by
    apply roots_eq_zero_iff_eq_zero_or_not_isRoot.mpr
    right
    intro x hx
    rw [IsRoot.def, hpdeg, hp'', hp'] at hx
    norm_num [p, eval_smul, smul_eq_mul] at hx
    nlinarith only [hx, sq_nonneg x, sq_nonneg (x ^ 2)]
  have hpos := h p (by rw [hpdeg]) (by rw [hpdeg]; decide)
  simp only [hg, hp, Multiset.card_zero, Nat.add_zero, Nat.lt_irrefl] at hpos

end MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted
