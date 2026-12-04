/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# The one-leg twin of a linear multistep method

For an autonomous equation on a real module, the one-leg twin uses the two characteristic
polynomials of the ordinary multistep method and evaluates the vector field only once, at the
weighted state. Normalizing the coefficients by the nonzero value `σ(1)` before applying the
one-leg formula makes the relation invariant under rescaling. The ordinary trace predicate is
not used; the same twin relation applies to scalar equations and to systems.

This is a relation on one window of a proposed sequence; it makes no assertion about
existence or uniqueness of an implicit update.

## References

* E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
  2 March 2022, §5, equations (95)–(96) and the trapezium example.
* E. Hairer and G. Wanner, [*Solving Ordinary Differential Equations II*](https://doi.org/10.1007/978-3-642-05221-7),
  2nd ed., §V.6, equations (6.5)–(6.6), for the convention `σ(1) = 1`.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For the autonomous equation `y' = f(y)` on a real module, the one-leg step at index `n` is
`A = (h * s) • f (s⁻¹ • B)`. Here `A` and `B` are the weighted sums of `y (n+j)` using the
first `k+1` coefficients of `rho` and `sigma`, respectively, and `s ≠ 0` is the sum of those
`σ` coefficients. For a method built by `linearMultistepMethod`, this sum is `sigma.eval 1`.
A zero sum does not define a one-leg step. -/
def IsOneLegStep (m : LinearMultistepData k) (f : E → E) (h : ℝ) (y : ℕ → E) (n : ℕ) : Prop :=
  let s := ∑ j : Fin (k + 1), m.sigma.coeff j.val
  s ≠ 0 ∧
    (∑ j : Fin (k + 1), m.rho.coeff j.val • y (n + j.val)) =
      (h * s) • f (s⁻¹ • ∑ j : Fin (k + 1), m.sigma.coeff j.val • y (n + j.val))

variable {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
  {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}
  {f : E → E} {h : ℝ} {y : ℕ → E} {n : ℕ}

/-- For the method built from `α, β`, put `s = ∑ j, β j` and let `A` and `B` be the weighted
sums of `y (n+j)` with coefficients `α` and `β`, respectively. The window is a one-leg step
if and only if `s ≠ 0` and `A = (h * s) • f (s⁻¹ • B)`. -/
theorem isOneLegStep_iff_coefficients :
    (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h y n ↔
      (∑ j, β j) ≠ 0 ∧
        (∑ j, α j • y (n + j.val)) =
          (h * ∑ j, β j) • f ((∑ j, β j)⁻¹ • ∑ j, β j • y (n + j.val)) := by
  have hr (j : Fin (k + 1)) : (linearMultistepMethod k hk α β hα h₀).rho.coeff j.val = α j := by
    rw [coeff_rho, dite_eq_left j.isLt]
  have hs (j : Fin (k + 1)) : (linearMultistepMethod k hk α β hα h₀).sigma.coeff j.val = β j := by
    rw [coeff_sigma, dite_eq_left j.isLt]
  simp only [IsOneLegStep, hr, hs]

/-- For `s = ∑ j, β j ≠ 0`, a window is a one-leg step exactly when the weighted sum
with coefficients `α j / s` equals `h • f` applied to the weighted sum with coefficients
`β j / s`. The weights act by real scalar multiplication. -/
theorem isOneLegStep_iff_normalized (hs : (∑ j, β j) ≠ 0) :
    (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h y n ↔
      (∑ j, (α j / (∑ i, β i)) • y (n + j.val)) =
        h • f (∑ j, (β j / (∑ i, β i)) • y (n + j.val)) := by
  have divide (a : Fin (k + 1) → ℝ) :
      (∑ j, (a j / (∑ i, β i)) • y (n + j.val)) =
        (∑ i, β i)⁻¹ • ∑ j, a j • y (n + j.val) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, div_eq_mul_inv, mul_comm (a j)]
  rw [isOneLegStep_iff_coefficients, and_iff_right hs, divide α, divide β,
    inv_smul_eq_iff₀ hs, smul_smul, mul_comm (∑ j, β j) h]

/-- Multiplying both coefficient lists by the same nonzero real `c` leaves the one-leg
step relation unchanged. The scaled leading-coefficient hypothesis implies `c ≠ 0`,
and no positivity of `c` is needed. -/
theorem isOneLegStep_scale_iff (c : ℝ)
    (hα' : c * α (Fin.last k) ≠ 0) (h₀' : c * α 0 ≠ 0 ∨ c * β 0 ≠ 0) :
    (linearMultistepMethod k hk (fun j => c * α j) (fun j => c * β j) hα' h₀').IsOneLegStep
        f h y n ↔
      (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h y n := by
  have hc : c ≠ 0 := left_ne_zero_of_mul hα'
  by_cases hs : (∑ j, β j) = 0
  · simp [isOneLegStep_iff_coefficients, ← Finset.mul_sum, hs]
  · have hcs : (∑ j, c * β j) ≠ 0 := by
      rw [← Finset.mul_sum]
      exact mul_ne_zero hc hs
    rw [isOneLegStep_iff_normalized hcs, isOneLegStep_iff_normalized hs]
    simp only [← Finset.mul_sum, mul_div_mul_left _ _ hc]

end MathlibExt.Analysis.Numerical.LinearMultistepData
