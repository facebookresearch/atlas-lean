/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistepConsistency
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Error coefficients of a linear multistep method -/

@[expose] public section

open Finset Polynomial Set

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

variable {k : ℕ}

/-- The `q`th moment of a list of stencil weights, at the integer offsets `j=0,…,k`.
In particular the zeroth moment is the sum of those weights, including the weight at zero.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, the sums following Eq. (47).

Derived here as common notation for those sums. -/
noncomputable def stencilMoment (a : Fin (k + 1) → ℝ) (q : ℕ) : ℝ :=
  ∑ j, a j * (j.val : ℝ) ^ q

/-- The coefficient `C_q` of `h^q y^(q)(x_n)` in the expansion of the unnormalized defect.
The zeroth coefficient is the sum of the sampled α weights. For `q+1` it is the corresponding
α moment divided by `(q+1)!` minus the β moment of degree `q` divided by `q!`.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, coefficients following Eq. (47), p. 27. -/
noncomputable def errorCoefficient (m : LinearMultistepData k) : ℕ → ℝ
  | 0 => stencilMoment (fun j : Fin (k + 1) => m.rho.coeff j.val) 0
  | q + 1 => stencilMoment (fun j : Fin (k + 1) => m.rho.coeff j.val) (q + 1) / (q + 1).factorial -
      stencilMoment (fun j : Fin (k + 1) => m.sigma.coeff j.val) q / q.factorial

/-- `C₀` is the unweighted sum of all sampled left-hand coefficients.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, `C₀` following Eq. (47). -/
theorem errorCoefficient_zero (m : LinearMultistepData k) :
    m.errorCoefficient 0 = ∑ j : Fin (k + 1), m.rho.coeff j.val := by
  simp [errorCoefficient, stencilMoment]

/-- `C₁` is the first sampled left-hand moment minus the right-hand weight sum.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, `C₁` following Eq. (47). -/
theorem errorCoefficient_one (m : LinearMultistepData k) :
    m.errorCoefficient 1 = stencilMoment (fun j : Fin (k + 1) => m.rho.coeff j.val) 1 -
      m.stencilWeightSum := by
  simp [errorCoefficient, stencilMoment, stencilWeightSum]

variable {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
  {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}

/-- For a method constructed from its coefficient lists, `C₀ = ρ(1)`. The statement uses the
actual characteristic polynomial from the constructor, not arbitrary polynomial record data.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, characteristic form of the consistency conditions after Eq. (47). -/
theorem errorCoefficient_zero_eq_rho :
    (linearMultistepMethod k hk α β hα h₀).errorCoefficient 0 =
      (linearMultistepMethod k hk α β hα h₀).rho.eval 1 := by
  rw [errorCoefficient_zero]
  change _ = (Polynomial.ofFn (k + 1) α).eval 1
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one]
  exact sum_congr rfl fun j _ => by rw [coeff_rho, dite_eq_left j.isLt]

/-- For a method constructed from coefficient lists, `C₁ = ρ′(1) − σ(1)`.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, characteristic form of the consistency conditions after Eq. (47). -/
theorem errorCoefficient_one_eq_derivative_rho_sub_sigma :
    (linearMultistepMethod k hk α β hα h₀).errorCoefficient 1 =
      (linearMultistepMethod k hk α β hα h₀).rho.derivative.eval 1 -
        (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 := by
  rw [errorCoefficient_one, stencilWeightSum_eq_sigma_eval_one]
  congr 1
  change _ = (Polynomial.ofFn (k + 1) α).derivative.eval 1
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  simp only [stencilMoment, Polynomial.derivative_monomial, Polynomial.eval_monomial,
    one_pow, mul_one]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_rho, dite_eq_left j.isLt, pow_one]

/-- The defect with value samples `y` and supplied derivative samples `dy`, before dividing by
`h` times the stencil weight sum. The base point is the leftmost sample, `x_n`.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, numerator of Eq. (46). -/
noncomputable def rawDefect (m : LinearMultistepData k) (y dy : ℝ → ℝ) (x h : ℝ) : ℝ :=
  ∑ j : Fin (k + 1),
    (m.rho.coeff j.val * y (x + (j.val : ℝ) * h) -
      h * m.sigma.coeff j.val * dy (x + (j.val : ℝ) * h))

/-- A full window of a solution uses the vector field along that solution as derivative samples.
The signed error is the raw defect divided by `h` times the weight sum.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Eq. (46). -/
theorem truncationError_eq_rawDefect {m : LinearMultistepData k} (hs : m.stencilWeightSum ≠ 0)
    {y : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hy : IsIntegralCurveOn y f (Icc a b)) (n : ℕ)
    (hn : a + ((n + k : ℕ) : ℝ) * h ≤ b) :
    m.truncationError hs y a b h hh n =
      m.rawDefect y (fun t => f t (y t)) (a + (n : ℝ) * h) h / (h * m.stencilWeightSum) := by
  rw [truncationError_eq_field hs hab hh hy n hn, rawDefect]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_add, add_mul, add_assoc]

/-- A polynomial test `y(t)=t^q` at base point zero has defect `q! h^q C_q`. This identity
includes the constant test and the convention `0^0 = 1` for the derivative of the affine test.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, expansion (47) and the coefficient identities.

Derived here by evaluating the stencil on a monomial. -/
theorem rawDefect_monomial (m : LinearMultistepData k) (q : ℕ) (h : ℝ) :
    m.rawDefect (fun t => t ^ q) (fun t => (q : ℝ) * t ^ (q - 1)) 0 h =
      (q.factorial : ℝ) * h ^ q * m.errorCoefficient q := by
  cases q with
  | zero => simp [rawDefect, errorCoefficient_zero]
  | succ q =>
    simp only [rawDefect, errorCoefficient, stencilMoment, zero_add, Nat.succ_sub_one,
      Nat.cast_succ, mul_pow]
    rw [sum_sub_distrib]
    have hq : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
    have hq' : ((q + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (q + 1)
    have ha : (∑ j : Fin (k + 1), m.rho.coeff j.val * ((j.val : ℝ) ^ (q + 1) * h ^ (q + 1))) =
        (∑ j : Fin (k + 1), m.rho.coeff j.val * (j.val : ℝ) ^ (q + 1)) * h ^ (q + 1) := by
      simp only [sum_mul, mul_assoc]
    have hb : (∑ j : Fin (k + 1), h * m.sigma.coeff j.val *
        ((q + 1 : ℝ) * ((j.val : ℝ) ^ q * h ^ q))) =
        (∑ j : Fin (k + 1), m.sigma.coeff j.val * (j.val : ℝ) ^ q) * (q + 1 : ℝ) * h ^ (q + 1) := by
      simp only [sum_mul, pow_succ]
      apply sum_congr rfl
      intro j _
      ring
    rw [ha, hb]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hq' ⊢
    field_simp [hq, hq']

/-- The first `p+1` error coefficients vanish exactly when all monomial defects of degrees
at most `p` vanish. This is the algebraic order test, independent of Taylor remainder bounds.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Eq. (47) and the characterization following Definition 6.

Derived here by using the exact monomial residuals. -/
theorem orderConditions_iff_monomialDefects (m : LinearMultistepData k) (p : ℕ) :
    (∀ q ≤ p, m.errorCoefficient q = 0) ↔
      ∀ q ≤ p, ∀ h : ℝ,
        m.rawDefect (fun x => x ^ q) (fun x => (q : ℝ) * x ^ (q - 1)) 0 h = 0 := by
  constructor
  · intro hc q hq h
    rw [rawDefect_monomial, hc q hq, mul_zero]
  · intro hm q hq
    have h := hm q hq 1
    rw [rawDefect_monomial, one_pow, mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.factorial_ne_zero q)

private theorem weighted_jet_sum (a : Fin (k + 1) → ℝ) (d : ℕ → ℝ) (r : ℕ)
    (h : ℝ) :
    (∑ j : Fin (k + 1), a j *
      ∑ q ∈ range r, d q * ((j.val : ℝ) * h) ^ q / q.factorial) =
      ∑ q ∈ range r, stencilMoment a q * h ^ q * d q / q.factorial := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [stencilMoment, sum_mul, sum_mul, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

/-- Inserting a polynomial jet of degree `r` and its derivative into the raw stencil leaves
exactly the finite sum `∑_{q=0}^r C_q h^q d_q`. There is no smoothness or approximation
hypothesis because the supplied samples are polynomials.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Eq. (47) and the formulas for its coefficients.

Derived here by exchanging the stencil and jet sums. -/
theorem rawDefect_jet (m : LinearMultistepData k) (r : ℕ) (d : ℕ → ℝ) (x h : ℝ) :
    m.rawDefect (fun t => ∑ q ∈ range (r + 1), d q * (t - x) ^ q / q.factorial)
      (fun t => ∑ q ∈ range r, d (q + 1) * (t - x) ^ q / q.factorial) x h =
      ∑ q ∈ range (r + 1), m.errorCoefficient q * h ^ q * d q := by
  simp only [rawDefect, add_sub_cancel_left, sum_sub_distrib]
  have hb : (∑ j : Fin (k + 1), h * m.sigma.coeff j.val *
      ∑ q ∈ range r, d (q + 1) * ((j.val : ℝ) * h) ^ q / q.factorial) =
      h * (∑ j : Fin (k + 1), m.sigma.coeff j.val *
        ∑ q ∈ range r, d (q + 1) * ((j.val : ℝ) * h) ^ q / q.factorial) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [hb, weighted_jet_sum, weighted_jet_sum]
  rw [sum_range_succ', sum_range_succ', mul_sum, add_sub_right_comm, ← sum_sub_distrib]
  simp only [errorCoefficient, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [pow_succ]
  ring

end MathlibExt.Analysis.Numerical.LinearMultistepData
