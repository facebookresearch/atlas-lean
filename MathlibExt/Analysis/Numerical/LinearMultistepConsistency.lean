/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Truncation error and consistency for linear multistep methods

Inserting an exact solution into a multistep formula generally leaves a nonzero residual.
Consistency requires its normalized value to tend to zero uniformly over the full mesh windows,
not just at a fixed index. Derivatives are taken within the interval so that neither endpoint
requires an extension of the solution as an integral curve beyond that interval.

## References

* Endre Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
  2 March 2022, §3.3, equation (46) and Definition 5, p. 26.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

variable {k : ℕ}

/-- Sum of the right-hand weights sampled by a `k`-step stencil. Coefficients above degree `k`
are not sampled, even when the polynomial in the data record has larger degree. -/
noncomputable def stencilWeightSum (m : LinearMultistepData k) : ℝ :=
  ∑ j : Fin (k + 1), m.sigma.coeff j.val

/-- On a method built from coefficient lists, the sampled weight sum is exactly `σ(1)`. -/
theorem stencilWeightSum_eq_sigma_eval_one {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
    {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0} :
    (linearMultistepMethod k hk α β hα h₀).stencilWeightSum =
      (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 := by
  rw [stencilWeightSum, sigma_eval_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sigma, dite_eq_left j.isLt]

/-- The signed truncation error at the window starting at `n` is the residual of the exact curve
`y`, divided by the positive step `h` times the nonzero sum of the sampled right-hand weights.
For a method built from coefficients this denominator is `h * σ(1)`. Derivatives at the samples
are taken within the closed time interval `[x₀, X]`. -/
noncomputable def truncationError (m : LinearMultistepData k) (_hσ : m.stencilWeightSum ≠ 0)
    (y : ℝ → ℝ) (x₀ X h : ℝ) (_hh : 0 < h) (n : ℕ) : ℝ :=
  let t (j : Fin (k + 1)) := x₀ + ((n + j.val : ℕ) : ℝ) * h
  (∑ j : Fin (k + 1), (m.rho.coeff j.val * y (t j) -
    h * m.sigma.coeff j.val * derivWithin y (Icc x₀ X) (t j))) / (h * m.stencilWeightSum)

/-- Consistency for a given solution `y` on `[x₀, X]`: for each tolerance, one positive
cutoff works for all smaller positive steps and all windows ending at or before `X`. -/
def IsConsistentAlong (m : LinearMultistepData k) (hσ : m.stencilWeightSum ≠ 0)
    (y : ℝ → ℝ) (x₀ X : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ h (hh : 0 < h), h < δ → ∀ n : ℕ,
    x₀ + ((n + k : ℕ) : ℝ) * h ≤ X → |m.truncationError hσ y x₀ X h hh n| < ε

/-- A method is consistent if it is consistent along every solution of every scalar initial
value problem on a forward interval. The field is jointly continuous on the closed time strip
and Lipschitz in the state with one bound for all times in that interval. The cutoff in
`IsConsistentAlong` is allowed to depend on the problem. -/
def IsConsistent (m : LinearMultistepData k) (hσ : m.stencilWeightSum ≠ 0) : Prop :=
  ∀ (f : ℝ → ℝ → ℝ) (x₀ X y₀ : ℝ), x₀ < X →
    ContinuousOn (Function.uncurry f) (Icc x₀ X ×ˢ univ) →
    (∃ L : NNReal, ∀ x ∈ Icc x₀ X, LipschitzWith L (f x)) →
    ∀ (y : ℝ → ℝ), y x₀ = y₀ → IsIntegralCurveOn y f (Icc x₀ X) →
      m.IsConsistentAlong hσ y x₀ X

/-- For a method constructed from coefficient lists, the normalizing factor is the step times
the sum of the right-hand coefficients. Neither list has to be normalized in advance. -/
theorem truncationError_eq_coefficients {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
    {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}
    (hσ : (linearMultistepMethod k hk α β hα h₀).stencilWeightSum ≠ 0)
    (y : ℝ → ℝ) (x₀ X h : ℝ) (hh : 0 < h) (n : ℕ) :
    (linearMultistepMethod k hk α β hα h₀).truncationError hσ y x₀ X h hh n =
      (∑ j, (α j * y (x₀ + ((n + j.val : ℕ) : ℝ) * h) -
        h * β j * derivWithin y (Icc x₀ X) (x₀ + ((n + j.val : ℕ) : ℝ) * h))) /
          (h * ∑ j, β j) := by
  dsimp only [truncationError]
  rw [stencilWeightSum_eq_sigma_eval_one, sigma_eval_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff_rho, coeff_sigma, dite_eq_left j.isLt]

/-- On a full mesh window of an integral curve, the derivative samples in the truncation error
can be replaced by evaluations of the vector field, including at the two interval endpoints. -/
theorem truncationError_eq_field {m : LinearMultistepData k} (hσ : m.stencilWeightSum ≠ 0)
    {y : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x₀ X h : ℝ} (hX : x₀ < X) (hh : 0 < h)
    (hy : IsIntegralCurveOn y f (Icc x₀ X)) (n : ℕ)
    (hn : x₀ + ((n + k : ℕ) : ℝ) * h ≤ X) :
    m.truncationError hσ y x₀ X h hh n =
      (∑ j : Fin (k + 1), let t := x₀ + ((n + j.val : ℕ) : ℝ) * h
        m.rho.coeff j.val * y t - h * m.sigma.coeff j.val * f t (y t)) /
          (h * m.stencilWeightSum) := by
  dsimp only [truncationError]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : x₀ + ((n + j.val : ℕ) : ℝ) * h ∈ Icc x₀ X := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le), ?_⟩
    apply le_trans _ hn
    apply add_le_add le_rfl
    have hj : n + j.val ≤ n + k := Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) n
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
  rw [(hy _ ht).derivWithin (uniqueDiffOn_Icc hX _ ht)]

/-- Every method with a nonzero normalizing weight is consistent along the zero solution of
the zero field: each of its windows has zero truncation error. -/
theorem isConsistentAlong_zero (m : LinearMultistepData k) (hσ : m.stencilWeightSum ≠ 0)
    (x₀ X : ℝ) : m.IsConsistentAlong hσ (fun _ ↦ 0) x₀ X := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun h hh _ n _ => ?_⟩
  simpa [truncationError] using hε

/-- The scheme `yₙ₊₁ + yₙ = h f(xₙ,yₙ)` is consistent along the zero solution but is not a
consistent method. For the same zero field with initial value one on `[0,1]`, the constant
unit solution gives truncation error `2/h` even in the first window. -/
theorem zero_solution_does_not_imply_consistency :
    let m := linearMultistepMethod 1 (by decide) ![1, 1] ![1, 0]
      (by norm_num [Fin.last]) (Or.inl (by norm_num))
    ∃ hσ : m.stencilWeightSum ≠ 0, m.IsConsistentAlong hσ (fun _ ↦ 0) 0 1 ∧ ¬m.IsConsistent hσ := by
  let m := linearMultistepMethod 1 (by decide) ![1, 1] ![1, 0]
    (by norm_num [Fin.last]) (Or.inl (by norm_num))
  have hσ : m.stencilWeightSum ≠ 0 := by
    rw [show m.stencilWeightSum = m.sigma.eval 1 from stencilWeightSum_eq_sigma_eval_one,
      show m.sigma.eval 1 = ∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j from sigma_eval_one]
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨hσ, isConsistentAlong_zero _ _ _ _, ?_⟩
  intro hc
  have hcurve : IsIntegralCurveOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ _ ↦ 0) (Icc 0 1) :=
    fun t _ ↦ hasDerivWithinAt_const t _ 1
  have along := hc (fun _ _ ↦ 0) 0 1 1 zero_lt_one continuousOn_const
    ⟨0, fun _ _ ↦ LipschitzWith.const 0⟩ _ rfl hcurve
  obtain ⟨δ, hδ, hbound⟩ := along 1 zero_lt_one
  let h := min (δ / 2) 1
  have hh : 0 < h := lt_min (half_pos hδ) zero_lt_one
  have hsmall : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hone : h ≤ 1 := min_le_right _ _
  have hw := hbound h hh hsmall 0 (by simpa using hone)
  rw [truncationError_eq_coefficients] at hw
  simp only [derivWithin_fun_const, Pi.zero_apply, mul_zero, sub_zero, mul_one] at hw
  change |(∑ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j) /
    (h * ∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j)| < 1 at hw
  norm_num [Fin.sum_univ_two, abs_div, abs_of_pos hh] at hw
  linarith [(div_lt_iff₀ hh).mp hw]

end MathlibExt.Analysis.Numerical.LinearMultistepData
