/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# The one-leg twin of a linear multistep method

For an autonomous scalar equation, the one-leg twin uses the two characteristic
polynomials of the ordinary multistep method, but evaluates the vector field only once,
at the weighted state. Dividing the coefficients by the nonzero value `σ(1)` before
applying the one-leg formula makes the relation invariant under rescaling.

This is a relation on one window of a proposed sequence; it makes no assertion about
existence or uniqueness of an implicit update.

## References

* E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
  2 March 2022, §5, equations (95)–(96) and the trapezium example. We express the
  one-leg step using coefficients normalized by the sum of the right-hand weights.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

variable {k : ℕ}

/-- For the autonomous equation `y' = f(y)`, the one-leg step at index `n` is
`A = h * s * f (B / s)`, where `A` and `B` are the weighted sums of `y (n+j)` using the
first `k+1` coefficients of `rho` and `sigma`, respectively, and `s ≠ 0` is the sum
of those `sigma` coefficients. For a method constructed by `linearMultistepMethod`,
this sum is `sigma.eval 1`. A zero sum does not define a one-leg step. -/
def IsOneLegStep (m : LinearMultistepData k) (f : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ)
    (n : ℕ) : Prop :=
  let s := ∑ j : Fin (k + 1), m.sigma.coeff j.val
  s ≠ 0 ∧
    (∑ j : Fin (k + 1), m.rho.coeff j.val * y (n + j.val)) =
      h * s * f ((∑ j : Fin (k + 1), m.sigma.coeff j.val * y (n + j.val)) / s)

variable {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
  {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}
  {f : ℝ → ℝ} {h : ℝ} {y : ℕ → ℝ} {n : ℕ}

/-- The normalization constant of a multistep method is the sum of its right-hand
coefficients, equivalently its second characteristic polynomial evaluated at `1`. -/
theorem sigma_eval_one : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 = ∑ j, β j := by
  change (Polynomial.ofFn (k + 1) β).eval 1 = _
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one]

/-- The one-leg step for given multistep coefficients evaluates `f` at one weighted state,
not at each state in the window. The weight sum `s = ∑ j, β j` must be nonzero. -/
theorem isOneLegStep_iff_coefficients :
    (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h y n ↔
      let s := ∑ j, β j
      s ≠ 0 ∧ (∑ j, α j * y (n + j.val)) = h * s * f ((∑ j, β j * y (n + j.val)) / s) := by
  have hr (j : Fin (k + 1)) : (linearMultistepMethod k hk α β hα h₀).rho.coeff j.val = α j := by
    rw [coeff_rho, dite_eq_left j.isLt]
  have hs (j : Fin (k + 1)) : (linearMultistepMethod k hk α β hα h₀).sigma.coeff j.val = β j := by
    rw [coeff_sigma, dite_eq_left j.isLt]
  simp only [IsOneLegStep, hr, hs]

/-- Dividing both coefficient lists by the nonzero right-hand coefficient sum gives the
normalized one-leg formula, with just one evaluation and no factor `s` outside `f`. -/
theorem isOneLegStep_iff_normalized (hs : (∑ j, β j) ≠ 0) :
    (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h y n ↔
      (∑ j, α j / (∑ i, β i) * y (n + j.val)) =
        h * f (∑ j, β j / (∑ i, β i) * y (n + j.val)) := by
  have divide (a : Fin (k + 1) → ℝ) :
      (∑ j, a j / (∑ i, β i) * y (n + j.val)) = (∑ j, a j * y (n + j.val)) / (∑ i, β i) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [isOneLegStep_iff_coefficients, and_iff_right hs, divide α, divide β, div_eq_iff hs]
  rw [mul_right_comm h]

/-- Multiplying both coefficient lists by any nonzero real `c` leaves the one-leg
step relation unchanged. In particular, the scaling factor need not be positive. -/
theorem isOneLegStep_scale_iff (c : ℝ) (hc : c ≠ 0)
    (hα' : c * α (Fin.last k) ≠ 0) (h₀' : c * α 0 ≠ 0 ∨ c * β 0 ≠ 0) :
    (linearMultistepMethod k hk (fun j => c * α j) (fun j => c * β j) hα' h₀').IsOneLegStep
        f h y n ↔
      (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h y n := by
  by_cases hs : (∑ j, β j) = 0
  · simp [isOneLegStep_iff_coefficients, ← Finset.mul_sum, hs]
  · have hcs : (∑ j, c * β j) ≠ 0 := by
      rw [← Finset.mul_sum]
      exact mul_ne_zero hc hs
    rw [isOneLegStep_iff_normalized hcs, isOneLegStep_iff_normalized hs]
    simp only [← Finset.mul_sum, mul_div_mul_left _ _ hc]

end MathlibExt.Analysis.Numerical.LinearMultistepData
