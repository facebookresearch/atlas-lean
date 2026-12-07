/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SetObservedCategoricalEM
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Tests for MAP EM with categorical data observed as sets

Three categories and two observations: observation `0` sees `{0, 1}` (a multi-category set),
observation `1` sees `{2}`. Weights `π = (1/2, 1/3, 1/6)` and pseudo-counts `c = (1, 0, 2)`, all
distinct, so that a swap of categories, of observations or of the roles of `π` and `c` changes the
ground-truth values, computed from the definitions:

* E-step: observation `0` has mass `1/2 + 1/3 = 5/6`, so `r₀ = (3/5, 2/5, 0)`; observation `1`
  has `r₁ = (0, 0, 1)`. Expected counts `E = (3/5, 2/5, 1)`.
* M-step: denominator `N + ∑ c = 2 + 3 = 5`, so `π' = (8/25, 2/25, 3/5)`.
* complete-data likelihood: `1/2 · 1/6 = 1/12` for `z = (0, 2)`, `0` for `z = (2, 2)`.
* observed-data posterior kernel: `(5/6)(1/6) · (1/2)¹ (1/3)⁰ (1/6)² = 5/2592` at `π`, and
  `(2/5)(3/5) · (8/25)¹ (2/25)⁰ (3/5)² = 432/15625` at `π'`.
* categorical law: mass `1/2` on `{0}`, `1/3` on `{1}`, `1/2` on `{1, 2}`; negative weights are
  clamped to `0`.

Negative examples rule out the unnormalized E-step, an M-step without pseudo-counts or with the
wrong denominator, and a complete-data likelihood that ignores the observed sets.
-/

@[expose] public section

set_option autoImplicit false

open ProbabilityTheory ProbabilityTheory.SetObservedCategorical MeasureTheory Finset
open MathlibExt.Probability (weightLaw)

namespace MathlibExtTest.Probability.Statistics.SetObservedCategoricalEM

/-- The observed sets: `{0, 1}` for observation `0` and `{2}` for observation `1`. -/
def S : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]

/-- The weights `(1/2, 1/3, 1/6)`. -/
noncomputable def π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- The pseudo-counts `(1, 0, 2)`. -/
noncomputable def c : Fin 3 → ℝ := ![1, 0, 2]

theorem π_nonneg : ∀ j, 0 ≤ π j := by
  intro j
  fin_cases j <;> simp [π]

theorem sum_π : ∑ j, π j = 1 := by
  simp [π, Fin.sum_univ_three]
  norm_num

theorem mass_pos : ∀ i, 0 < ∑ j ∈ S i, π j := by
  intro i
  fin_cases i <;> norm_num [S, π]

theorem c_nonneg : ∀ j, 0 ≤ c j := by
  intro j
  fin_cases j <;> simp [c]

theorem denom_pos : 0 < ((2 : ℕ) : ℝ) + ∑ j, c j := by
  simp [c, Fin.sum_univ_three]
  norm_num

/-! ### E-step weights, by unfolding the definition -/

theorem responsibility_zero_zero : responsibility S π 0 0 = 3 / 5 := by
  simp [responsibility, S, π]
  norm_num

theorem responsibility_zero_one : responsibility S π 0 1 = 2 / 5 := by
  simp [responsibility, S, π]
  norm_num

theorem responsibility_zero_two : responsibility S π 0 2 = 0 := by
  simp [responsibility, S]

theorem responsibility_one_two : responsibility S π 1 2 = 1 := by
  simp [responsibility, S, π]

theorem responsibility_one_zero : responsibility S π 1 0 = 0 := by
  simp [responsibility, S]

/-- The E-step is normalized over the observed set: the raw weight `π₀ = 1/2` is not it. -/
theorem responsibility_zero_zero_ne : responsibility S π 0 0 ≠ 1 / 2 := by
  rw [responsibility_zero_zero]
  norm_num

/-! ### Expected counts and the M-step -/

theorem expectedCount_values :
    expectedCount S π 0 = 3 / 5 ∧ expectedCount S π 1 = 2 / 5 ∧ expectedCount S π 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [expectedCount, Fin.sum_univ_two, responsibility, S, π] <;> norm_num

theorem mapStep_zero : mapStep S c π 0 = 8 / 25 := by
  simp [mapStep, expectedCount, Fin.sum_univ_two, Fin.sum_univ_three, responsibility, S, π, c]
  norm_num

theorem mapStep_one : mapStep S c π 1 = 2 / 25 := by
  simp [mapStep, expectedCount, Fin.sum_univ_two, Fin.sum_univ_three, responsibility, S, π, c]
  norm_num

theorem mapStep_two : mapStep S c π 2 = 3 / 5 := by
  simp [mapStep, expectedCount, Fin.sum_univ_two, Fin.sum_univ_three, responsibility, S, π, c]
  norm_num

/-- Without pseudo-counts the M-step would give `(3/5) / 2 = 3/10`. -/
theorem mapStep_zero_ne_no_prior : mapStep S c π 0 ≠ 3 / 10 := by
  rw [mapStep_zero]
  norm_num

/-- With denominator `∑ c = 3` instead of `N + ∑ c = 5` the M-step would give `(8/5) / 3`. -/
theorem mapStep_zero_ne_wrong_denominator : mapStep S c π 0 ≠ 8 / 15 := by
  rw [mapStep_zero]
  norm_num

/-- The module's normalization theorem agrees with the direct values. -/
example : mapStep S c π 0 + mapStep S c π 1 + mapStep S c π 2 = 1 := by
  rw [mapStep_zero, mapStep_one, mapStep_two]
  norm_num

example : ∑ j, mapStep S c π j = 1 := sum_mapStep mass_pos denom_pos

/-! ### Complete-data likelihood -/

theorem completeLikelihood_zero_two : completeLikelihood S π ![0, 2] = 1 / 12 := by
  simp [completeLikelihood, Fin.prod_univ_two, S, π]
  norm_num

/-- An assignment outside an observed set has likelihood `0`, although `π₂ · π₂ ≠ 0`. -/
theorem completeLikelihood_two_two : completeLikelihood S π ![2, 2] = 0 := by
  simp [completeLikelihood, Fin.prod_univ_two, S]

theorem completeLikelihood_one_two : completeLikelihood S π ![1, 2] = 1 / 18 := by
  simp [completeLikelihood, Fin.prod_univ_two, S, π]
  norm_num

/-- Marginalizing the complete-data likelihood gives `(5/6)(1/6) = 5/36`. -/
example : ∑ z : Fin 2 → Fin 3, completeLikelihood S π z = 5 / 36 := by
  rw [sum_completeLikelihood]
  simp [Fin.prod_univ_two, S, π]
  norm_num

/-! ### Observed-data posterior kernel -/

theorem posteriorKernel_π : posteriorKernel S c π = 5 / 2592 := by
  simp [posteriorKernel, Fin.prod_univ_two, Fin.prod_univ_three, S, π, c]
  norm_num

theorem posteriorKernel_mapStep : posteriorKernel S c (mapStep S c π) = 432 / 15625 := by
  have hS0 : S 0 = {0, 1} := rfl
  have hS1 : S 1 = {2} := rfl
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = 0 := rfl
  have hc2 : c 2 = 2 := rfl
  rw [posteriorKernel, Fin.prod_univ_two, Fin.prod_univ_three, hS0, hS1,
    sum_pair (show (0 : Fin 3) ≠ 1 by decide), sum_singleton, hc0, hc1, hc2, mapStep_zero,
    mapStep_one, mapStep_two, Real.rpow_one, Real.rpow_zero, Real.rpow_two]
  norm_num

/-- The EM step raised the kernel, as the ascent theorem says. -/
example : posteriorKernel S c π < posteriorKernel S c (mapStep S c π) := by
  rw [posteriorKernel_π, posteriorKernel_mapStep]
  norm_num

example : posteriorKernel S c π ≤ posteriorKernel S c (mapStep S c π) :=
  posteriorKernel_le_posteriorKernel_mapStep π_nonneg sum_π mass_pos c_nonneg denom_pos

/-! ### The categorical law -/

theorem weightLaw_singleton_zero : weightLaw π {0} = ENNReal.ofReal (1 / 2) := by
  simp [weightLaw, Fin.sum_univ_three, π]

theorem weightLaw_singleton_one : weightLaw π {1} = ENNReal.ofReal (1 / 3) := by
  simp [weightLaw, Fin.sum_univ_three, π]

/-- The mass of `{1}` is `1/3`, not `1/2`. -/
theorem weightLaw_singleton_one_ne : weightLaw π {1} ≠ ENNReal.ofReal (1 / 2) := by
  rw [weightLaw_singleton_one]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
  norm_num at this

theorem weightLaw_pair : weightLaw π {1, 2} = ENNReal.ofReal (1 / 2) := by
  have h := weightLaw_apply_finset π_nonneg ({1, 2} : Finset (Fin 3))
  simp only [coe_insert, coe_singleton] at h
  rw [h]
  congr 1
  simp [π]
  norm_num

/-- A negative weight is clamped to `0`. -/
theorem weightLaw_negative : weightLaw ![-1, 1, 0] {0} = 0 := by
  simp [weightLaw, Fin.sum_univ_three]

/-- The E-step weight `3/5` is the conditional probability of the first draw being `0`. -/
example :
    (Measure.pi fun _ : Fin 2 => weightLaw π)[|{z | ∀ i, z i ∈ S i}] {z | z 0 = 0} =
      ENNReal.ofReal (3 / 5) := by
  rw [cond_pi_weightLaw_eval π_nonneg mass_pos, responsibility_zero_zero]

end MathlibExtTest.Probability.Statistics.SetObservedCategoricalEM
