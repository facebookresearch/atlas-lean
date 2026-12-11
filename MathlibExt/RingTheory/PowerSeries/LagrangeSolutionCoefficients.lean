/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.PowerSeries.LagrangeBurmannCoefficient
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! # Coefficient extraction for an implicit series with a rational kernel -/

@[expose] public section

namespace PowerSeries

/-- For sequences `p,q` in a semiring, start with `b₀ = p₀` and put
`bₙ₊₁ = pₙ₊₁ + ∑ᵢ₌₀ⁿ bᵢ qₙ₋ᵢ`. This computes the solution of `B = P + XBQ`.
Sources: the Cauchy product formula; recurrence derived here. -/
def feedbackCoeff {R : Type*} [Semiring R] (p q : ℕ → R) : ℕ → R
  | 0 => p 0
  | n + 1 => p (n + 1) + ∑ i : Fin (n + 1), feedbackCoeff p q i.val * q (n - i.val)
termination_by n => n
decreasing_by exact i.isLt

private theorem coeff_mul_fin {R : Type*} [Semiring R] (a b : PowerSeries R) (n : ℕ) :
    coeff n (a * b) = ∑ i : Fin (n + 1), coeff i.val a * coeff (n - i.val) b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Fin.sum_univ_eq_sum_range (fun i => coeff i a * coeff (n - i) b) _).symm

/-- For sequences `p,q` in a semiring, the series of their feedback coefficients satisfies
`B = P + XBQ`, where `P` and `Q` have coefficient sequences `p` and `q` respectively.
Sources: the Cauchy product formula; derived here. -/
theorem feedbackCoeff_series {R : Type*} [Semiring R] (p q : ℕ → R) :
    mk (feedbackCoeff p q) = mk p + X * (mk (feedbackCoeff p q) * mk q) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, feedbackCoeff]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mul_fin, coeff_mk, feedbackCoeff]
    simp only [coeff_mk]

/-- For a sequence `b` in a semiring, convolve with `b` exactly `m` times, starting
from the unit sequence (one in degree zero and zero elsewhere), and return term `n`.
Sources: the Cauchy product formula, iterated. -/
def convolutionPowerCoeff {R : Type*} [Semiring R] (b : ℕ → R) : ℕ → ℕ → R
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => ∑ i : Fin (n + 1), convolutionPowerCoeff b m i.val * b (n - i.val)

/-- For any sequence `b` in a semiring and natural numbers `m,n`, the iterated convolution
at `n` is coefficient `n` in the `m`-th power of the series with coefficients `b`.
Sources: the Cauchy product formula, iterated. -/
theorem coeff_pow_mk_eq_convolutionPowerCoeff {R : Type*} [Semiring R] (b : ℕ → R) (m n : ℕ) :
    coeff n ((mk b) ^ m) = convolutionPowerCoeff b m n := by
  induction m generalizing n with
  | zero => simp [convolutionPowerCoeff, coeff_one]
  | succ m ih => simp [pow_succ, coeff_mul_fin, ih, convolutionPowerCoeff]

private theorem unit_linear {K : Type*} [Field K] (f : PowerSeries K) (h : constantCoeff f ≠ 0) :
    IsUnit (coeff 1 (X * f⁻¹)) := by
  simpa [coeff_one_mul, constantCoeff_inv] using (inv_ne_zero h).isUnit

/-- For a series `f` over a field with nonzero constant term, take the compositional inverse
of `X/f`. It has zero constant term and solves `Y = X f(Y)`.
Sources: P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Appendix A.6. -/
noncomputable def lagrangeSolution {K : Type*} [Field K] (f : PowerSeries K)
    (h : constantCoeff f ≠ 0) : PowerSeries K :=
  (X * f⁻¹).substInvOfIsUnit (by
    simpa [coeff_one_mul, constantCoeff_inv] using (inv_ne_zero h).isUnit)

/-- Over a field, if `f` has nonzero constant term then the inverse of `X/f` has constant
term zero and satisfies `Y = X f(Y)` as a formal power-series identity.
Sources: P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Appendix A.6. -/
theorem lagrangeSolution_spec {K : Type*} [Field K] (f : PowerSeries K)
    (h : constantCoeff f ≠ 0) :
    constantCoeff (lagrangeSolution f h) = 0 ∧
      lagrangeSolution f h = X * subst (lagrangeSolution f h) f := by
  let y := lagrangeSolution f h
  have h0 : constantCoeff y = 0 := by simp [y, lagrangeSolution]
  have hs := HasSubst.of_constantCoeff_zero' h0
  have hi : subst y (X * f⁻¹) = X :=
    subst_substInvOfIsUnit_right _ (by simp) (unit_linear f h)
  rw [subst_mul hs, subst_X hs] at hi
  have hu : subst y f⁻¹ * subst y f = 1 := by
    rw [← subst_mul hs, PowerSeries.inv_mul_cancel f h]
    rw [← coe_substAlgHom (R := K) hs, map_one]
  refine ⟨h0, ?_⟩
  change y = X * subst y f
  rw [← hi, mul_assoc, hu, mul_one]

/-- For a series `f` over a field with nonzero constant term and `n ≥ 0`, the labelled
coefficient `(n+1)! [X^(n+1)]Y` of the inverse `Y` of `X/f` equals `n! [X^n]f^(n+1)`.
Sources: P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Appendix A.6,
Lagrange inversion; factorial form derived here. -/
theorem factorial_coeff_lagrangeSolution {K : Type*} [Field K] (f : PowerSeries K)
    (h : constantCoeff f ≠ 0) (n : ℕ) :
    ((n + 1).factorial : K) * coeff (n + 1) (lagrangeSolution f h) =
      (n.factorial : K) * coeff n (f ^ (n + 1)) := by
  obtain ⟨h0, he⟩ := lagrangeSolution_spec f h
  have hs := HasSubst.of_constantCoeff_zero' h0
  have hc := fps_lagrange_burmann_coeff' _ f X he (n + 1) (Nat.succ_pos n)
  rw [subst_X hs, derivative_X, one_mul, Nat.add_sub_cancel] at hc
  rw [Nat.factorial_succ, Nat.cast_mul, ← hc]
  ring

end PowerSeries
