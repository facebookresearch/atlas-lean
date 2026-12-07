/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TaskAllocation.TwoTask
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.TaskAllocation`

A colony with two task groups, `r = 10`, `b = 1`, `s = 2`, mortalities `(1, 2)` and unit
thresholds, demand growths and efficiencies:
* it satisfies the hypotheses of `ResponseThresholdColony.two_task_allocation`, so its equilibrium
  with the smaller colony is unstable, and those of `ResponseThresholdColony.basic_dynamics`;
* the empty colony with every worker inside and demands `(5, 5)` is an equilibrium, at which
  neither `D₁ = γ₁ / (α₁ x₁)` nor `r N^(s-1) / (b + N^s) = μ₁ x₁ + μ₂ x₂` holds: the equilibrium
  relations need `N ≠ 0`.

At equality in the condition, `r² = 4 b μ₂²` with `s = 2`, `f(N_c(μ₂), μ₂) < 0` fails. The
threshold for `μ₁ = 1` and `ρ = 1` is `1 - √2 / 2`.
-/

namespace DomainsTest.Biology.Ecology.TaskAllocation

open Domains.Biology.Ecology.TaskAllocation
open Domains.Biology.Ecology.TaskAllocation.ResponseThresholdColony

/-- The test colony. -/
noncomputable def P₀ : ResponseThresholdColony (Fin 2) :=
  ⟨10, 1, 2, ![1, 2], ![1, 1], ![1, 1], ![1, 1]⟩

theorem P₀_positive : P₀.Positive := by
  refine ⟨by norm_num [P₀], by norm_num [P₀], by norm_num [P₀], fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> norm_num [P₀]

theorem P₀_condition : P₀.alleeGap (P₀.μ 1) (P₀.criticalSize (P₀.μ 1)) < 0 := by
  rw [alleeGap_criticalSize_neg_iff rfl (by norm_num [P₀])]
  norm_num [P₀]

/-- The equilibrium of the test colony with the smaller colony is unstable. -/
example : ∃ ε > 0, ∀ δ > 0, ∃ z₀ ∈ stateSpace (Fin 2),
    ‖z₀ - P₀.twoTaskPoint (colonySizeMinus P₀.r P₀.b
      (P₀.μ 0 * insideAllocation (P₀.μ 0) (P₀.μ 1) (P₀.relativeDemand 1 / P₀.relativeDemand 0) +
        P₀.μ 1 * (1 - insideAllocation (P₀.μ 0) (P₀.μ 1)
          (P₀.relativeDemand 1 / P₀.relativeDemand 0))))
      (insideAllocation (P₀.μ 0) (P₀.μ 1) (P₀.relativeDemand 1 / P₀.relativeDemand 0))‖ < δ ∧
    ∃ T, 0 ≤ T ∧ ∃ z : ℝ → ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ), z 0 = z₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt z (P₀.colonyField (z t)) t) ∧
      ε ≤ ‖z T - P₀.twoTaskPoint (colonySizeMinus P₀.r P₀.b
        (P₀.μ 0 * insideAllocation (P₀.μ 0) (P₀.μ 1) (P₀.relativeDemand 1 / P₀.relativeDemand 0) +
          P₀.μ 1 * (1 - insideAllocation (P₀.μ 0) (P₀.μ 1)
            (P₀.relativeDemand 1 / P₀.relativeDemand 0))))
        (insideAllocation (P₀.μ 0) (P₀.μ 1) (P₀.relativeDemand 1 / P₀.relativeDemand 0))‖ :=
  (two_task_allocation P₀_positive rfl (by norm_num [P₀]) P₀_condition).2.2.1

/-- The test colony has the four roots of `basic_dynamics`. -/
example : ∃ N₁m N₁p Nmm Nmp : ℝ, 0 < N₁m ∧
    P₀.alleeGap 1 N₁m = 0 ∧ P₀.alleeGap 1 N₁p = 0 ∧ P₀.alleeGap 2 Nmm = 0 ∧
      P₀.alleeGap 2 Nmp = 0 ∧ N₁m ≤ Nmm ∧ Nmm < Nmp ∧ Nmp ≤ N₁p ∧
      (1 < (2 : ℝ) → N₁m < Nmm ∧ Nmp < N₁p) ∧
      (∀ N, 0 ≤ N → P₀.alleeGap 1 N = 0 → N = N₁m ∨ N = N₁p) ∧
      (∀ N, 0 ≤ N → P₀.alleeGap 2 N = 0 → N = Nmm ∨ N = Nmp) :=
  exists_alleeRoots (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀]) one_pos
    (by norm_num) P₀_condition

/-- **The equilibrium relations fail for the empty colony.** With no workers, every worker inside
and demands `(5, 5)`, the field vanishes, but `D₁ = 5 ≠ γ₁ / (α₁ x₁) = 1` and the recruitment `0`
differs from the allocation-weighted mortality `1`. -/
theorem empty_colony_equilibrium :
    P₀.colonyField (0, ![1, 0], ![5, 5]) = 0 ∧ (![5, 5] : Fin 2 → ℝ) 0 ≠ P₀.γ 0 / (P₀.α 0 * 1) ∧
      P₀.recruitment 0 ≠ ∑ j, P₀.μ j * (![1, 0] : Fin 2 → ℝ) j := by
  have h0 : P₀.recruitment 0 = 0 := by
    norm_num [recruitment, P₀]
  have h0' : (⟨10, 1, 2, ![1, 2], ![1, 1], ![1, 1], ![1, 1]⟩ :
      ResponseThresholdColony (Fin 2)).recruitment 0 = 0 := h0
  refine ⟨Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)), by norm_num [P₀], ?_⟩
  · simp [colonyField]
  · fin_cases i <;> simp [colonyField, h0', totalStimulus, Fin.sum_univ_two, P₀]
  · fin_cases i <;> simp [colonyField]
  · rw [h0]
    norm_num [P₀, Fin.sum_univ_two]

/-- At equality in the condition, `r² = 4 b μ₂²` with `s = 2`, the condition fails. -/
example :
    ¬ (⟨4, 1, 2, ![1, 2], ![1, 1], ![1, 1], ![1, 1]⟩ : ResponseThresholdColony (Fin 2)).alleeGap 2
      ((⟨4, 1, 2, ![1, 2], ![1, 1], ![1, 1], ![1, 1]⟩ :
        ResponseThresholdColony (Fin 2)).criticalSize 2) < 0 := by
  rw [alleeGap_criticalSize_neg_iff rfl (by norm_num)]
  norm_num

/-- The threshold for `μ₁ = 1` and `ρ = 1`. -/
example : allocationThreshold 1 1 = 1 - √2 / 2 := by
  have h8 : √((1 : ℝ) ^ 2 * (1 + 1) ^ 2 + 4 * 1 * 1) = 2 * √2 := by
    rw [show (1 : ℝ) ^ 2 * (1 + 1) ^ 2 + 4 * 1 * 1 = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold allocationThreshold
  rw [h8]
  ring

end DomainsTest.Biology.Ecology.TaskAllocation
