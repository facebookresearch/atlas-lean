/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Appell identities for formal power series operators

For a formal power series `S` over `ℂ`, the polynomials `S(D)(X^n)` satisfy
an index-shift identity, a scaling identity, and a reflection identity for each
nonzero complex scale `lam` and each natural number `n`. We extract coefficients
from the exponential generating function $S(t)e^{xt}$.

## References

* Nouara Mokhtari, Rachid Boumahdi, and Farid Bencherif,
  *Generalizations of Several Explicit Formulas for Euler Polynomials*, INTEGERS 25 (2025),
  Article A65, pp. 1–15, Section 1 and Lemma 2.1 (equations (5)–(8), pp. 4–5).
  https://math.colgate.edu/~integers/z65/z65.pdf
-/

@[expose] public section

open Polynomial

namespace MathlibExt.NumberTheory.EulerPolynomialFormulasWanted

/-- The composition operator `S(D) = ∑_k s_k D^k` of a formal
power series `S = ∑_k s_k z^k`, applied to a polynomial `p`
(the sum is finite: `D^k p = 0` for `k > deg p`).

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Section 1 (composition operators). -/
noncomputable def powerSeriesOp {R : Type*} [CommRing R]
    (S : PowerSeries R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    PowerSeries.coeff k S • derivative^[k] p

/-- `S(D)(1) = S(0)`.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Section 1 (composition operators). -/
theorem powerSeriesOp_one {R : Type*} [CommRing R]
    (S : PowerSeries R) :
    powerSeriesOp S 1 = C (PowerSeries.constantCoeff S) := by
  simp [powerSeriesOp, Polynomial.smul_eq_C_mul]

/-- **Action on the indeterminate.** Over a nontrivial commutative ring, applying `S(D)` to
`X` gives `S(0) * X + [t^1]S`. -/
theorem powerSeriesOp_X {R : Type*} [CommRing R] [Nontrivial R] (S : PowerSeries R) :
    powerSeriesOp S X = C (PowerSeries.constantCoeff S) * X + C (PowerSeries.coeff 1 S) := by
  simp [powerSeriesOp, Finset.sum_range_succ, Polynomial.smul_eq_C_mul]

/- Equation (8): expand the Cauchy product and compare with the iterated derivatives. -/
private theorem eval_powerSeriesOp_X_pow (S : PowerSeries ℂ) (n : ℕ) (x : ℂ) :
    (powerSeriesOp S (X ^ n)).eval x =
      n.factorial * PowerSeries.coeff n (S * PowerSeries.rescale x (PowerSeries.exp ℂ)) := by
  simp only [powerSeriesOp, natDegree_X_pow, eval_finsetSum, iterate_derivative_X_pow_eq_C_mul,
    eval_smul, smul_eq_mul, eval_mul, eval_natCast, eval_pow, eval_X, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfact : ((n - k).factorial : ℂ) * n.descFactorial k = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (Finset.mem_range_succ_iff.mp hk)
  have hne : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfact]
  field_simp

private theorem derivative_rescale_exp (x : ℂ) :
    PowerSeries.derivative (PowerSeries.rescale x (PowerSeries.exp ℂ)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  ext k
  have h := congrArg (PowerSeries.coeff k) (PowerSeries.derivative_exp ℂ)
  rw [PowerSeries.coeff_derivative] at h
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, pow_succ, ← h]
  ring

/-- **Lemma 2.1**: for the polynomial sequence
`A_n(x) = S(D)(xⁿ)` associated with a composition operator
`S(D)` and nonzero `λ`:
`A_{n+1}(x) - x A_n(x) = S'(D)(xⁿ)`,
`A_n(λx) = λⁿ S(D/λ)(xⁿ)` and
`(-1)ⁿ A_n(λ - x) = e^{-λD} S(-D)(xⁿ)`.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Lemma 2.1. -/
theorem powerSeriesOp_appell_identities
    (S : PowerSeries ℂ) (lam : ℂ) (hlam : lam ≠ 0) (n : ℕ) :
    powerSeriesOp S (X ^ (n + 1)) - X * powerSeriesOp S (X ^ n) =
        powerSeriesOp (PowerSeries.derivative S) (X ^ n) ∧
      (powerSeriesOp S (X ^ n)).comp (C lam * X) =
        lam ^ n • powerSeriesOp (PowerSeries.rescale lam⁻¹ S) (X ^ n) ∧
      (-1 : ℂ) ^ n • (powerSeriesOp S (X ^ n)).comp (C lam - X) =
        powerSeriesOp
          (PowerSeries.rescale (-lam) (PowerSeries.exp ℂ) *
            PowerSeries.rescale (-1) S) (X ^ n) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) Nat.cast_injective
  refine ⟨Polynomial.funext fun x => ?_, Polynomial.funext fun x => ?_,
    Polynomial.funext fun x => ?_⟩
  · have h : PowerSeries.coeff (n + 1) (S * PowerSeries.rescale x (PowerSeries.exp ℂ)) *
        ((n : ℂ) + 1) =
      x * PowerSeries.coeff n (S * PowerSeries.rescale x (PowerSeries.exp ℂ)) +
        PowerSeries.coeff n
          (PowerSeries.derivative S * PowerSeries.rescale x (PowerSeries.exp ℂ)) := by
      rw [← PowerSeries.coeff_derivative, PowerSeries.derivative.leibniz,
        smul_eq_mul, smul_eq_mul, derivative_rescale_exp, mul_left_comm S,
        map_add, PowerSeries.coeff_C_mul,
        mul_comm (PowerSeries.rescale x (PowerSeries.exp ℂ)) (PowerSeries.derivative S)]
    simp only [eval_sub, eval_mul, eval_X, eval_powerSeriesOp_X_pow,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (n.factorial : ℂ) * h
  · simp only [eval_comp, eval_mul, eval_C, eval_X, eval_smul, smul_eq_mul,
      eval_powerSeriesOp_X_pow]
    have h : PowerSeries.rescale lam
        (PowerSeries.rescale lam⁻¹ S * PowerSeries.rescale x (PowerSeries.exp ℂ)) =
        S * PowerSeries.rescale (lam * x) (PowerSeries.exp ℂ) := by
      rw [map_mul, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, inv_mul_cancel₀ hlam]
      simp [mul_comm x lam]
    rw [← h, PowerSeries.coeff_rescale]
    ac_rfl
  · simp only [eval_smul, smul_eq_mul, eval_comp, eval_sub, eval_C, eval_X,
      eval_powerSeriesOp_X_pow]
    have h : PowerSeries.rescale (-1 : ℂ) (S * PowerSeries.rescale (lam - x) (PowerSeries.exp ℂ)) =
        (PowerSeries.rescale (-lam) (PowerSeries.exp ℂ) * PowerSeries.rescale (-1) S) *
          PowerSeries.rescale x (PowerSeries.exp ℂ) := by
      rw [map_mul, PowerSeries.rescale_rescale, show (lam - x) * (-1) = -lam + x by ring,
        ← PowerSeries.exp_mul_exp_eq_exp_add, mul_left_comm (PowerSeries.rescale (-1) S),
        ← mul_assoc]
    rw [← h, PowerSeries.coeff_rescale]
    ac_rfl

end MathlibExt.NumberTheory.EulerPolynomialFormulasWanted
