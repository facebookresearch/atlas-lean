/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ShiftedSoftmaxRounding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shifted softmax rounding tests

Exercise `Cslib.MachineLearning.softmax_shifted_rounding_error` with three unequal scores,
nonzero errors, and both orders of the indices other than the maximizing index.
-/

namespace CSLibExtTest.ComputerScience.ShiftedSoftmaxRounding

open Cslib.MachineLearning

private noncomputable def scores : Fin 3 → ℝ := ![0, 1, -1]

private noncomputable def weights (u : ℝ) (i : Fin 3) : ℝ :=
  Real.exp ((scores i - scores 1) * (1 + u)) * (1 + u)

private noncomputable def computed (u : ℝ) (order : List (Fin 3)) (i : Fin 3) : ℝ :=
  (weights u i / ((1 + order.foldl (fun s j => (s + weights u j) * (1 - u)) 0) *
    (1 + u))) * (1 - u)

private lemma admissible (u : ℝ) (hu : 0 ≤ u) (order : List (Fin 3))
    (hp : order.Perm ((List.finRange 3).filter (fun i => i != (1 : Fin 3)))) :
    IsShiftedSoftmaxEvaluation scores 1 u (computed u order) := by
  refine ⟨order, (fun i => (scores i - scores 1) * (1 + u)), weights u,
    (fun _ => u), (fun _ => u), (fun _ => -u), (fun _ => -u), u,
    ((1 + order.foldl (fun s j => (s + weights u j) * (1 - u)) 0) * (1 + u)),
    hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (abs_of_nonneg hu).le
  · intro i; exact (abs_of_nonneg hu).le
  · intro i; simpa only [abs_neg] using (abs_of_nonneg hu).le
  · intro i; simpa only [abs_neg] using (abs_of_nonneg hu).le
  · exact (abs_of_nonneg hu).le
  · intro i; rfl
  · intro i; rfl
  · simp only [sub_eq_add_neg]
  · intro i; simp only [computed, sub_eq_add_neg]

example : ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧
    ∀ u : ℝ, 0 < u → u ≤ u₀ →
      (‖softmax scores - computed u [0, 2]‖ / ‖softmax scores‖ ≤ 9 * u + C * u ^ 2) ∧
      (‖softmax scores - computed u [2, 0]‖ / ‖softmax scores‖ ≤ 9 * u + C * u ^ 2) := by
  obtain ⟨C, hC, u₀, hu₀, h⟩ := softmax_shifted_rounding_error 3 (by decide) scores
  have hmax : ∀ i, scores i ≤ scores 1 := by intro i; fin_cases i <;> norm_num [scores]
  have hmin : ∀ i, scores 2 ≤ scores i := by intro i; fin_cases i <;> norm_num [scores]
  have hcoefficient : ((3 : ℕ) : ℝ) + 2 + 2 * (scores 1 - scores 2) = 9 := by norm_num [scores]
  refine ⟨C, hC, u₀, hu₀, fun u hu hule => ?_⟩
  constructor
  · simpa only [hcoefficient] using h 1 2 hmax hmin u hu hule (computed u [0, 2])
      (admissible u hu.le [0, 2] (by decide))
  · simpa only [hcoefficient] using h 1 2 hmax hmin u hu hule (computed u [2, 0])
      (admissible u hu.le [2, 0] (by decide))

example (u : ℝ) : weights u 1 = 1 + u := by simp [weights]

example (u : ℝ) :
    ([0, 2] : List (Fin 3)).foldl (fun s j => (s + weights u j) * (1 - u)) 0 -
      ([2, 0] : List (Fin 3)).foldl (fun s j => (s + weights u j) * (1 - u)) 0 =
      (weights u 2 - weights u 0) * u * (1 - u) := by
  simp only [List.foldl_cons, List.foldl_nil]
  ring

example : ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧
    ∀ (k l : Fin 4), (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) →
      ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ gHat : Fin 4 → ℝ,
        IsShiftedSoftmaxEvaluation ![1, 1, 0, 0] k u gHat →
          ‖softmax ![1, 1, 0, 0] - gHat‖ / ‖softmax ![1, 1, 0, 0]‖ ≤
            8 * u + C * u ^ 2 := by
  obtain ⟨C, hC, u₀, hu₀, h⟩ := softmax_shifted_rounding_error 4 (by decide) ![1, 1, 0, 0]
  refine ⟨C, hC, u₀, hu₀, fun k l hk hl u hu hule gHat heval => ?_⟩
  have hmax : ∀ i : Fin 4, (![1, 1, 0, 0] : Fin 4 → ℝ) i ≤ ![1, 1, 0, 0] k := by
    rcases hk with rfl | rfl <;> intro i <;> fin_cases i <;> norm_num
  have hmin : ∀ i : Fin 4, (![1, 1, 0, 0] : Fin 4 → ℝ) l ≤ ![1, 1, 0, 0] i := by
    rcases hl with rfl | rfl <;> intro i <;> fin_cases i <;> norm_num
  have hcoefficient : ((4 : ℕ) : ℝ) + 2 + 2 *
      ((![1, 1, 0, 0] : Fin 4 → ℝ) k - ![1, 1, 0, 0] l) = 8 := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> norm_num
  simpa only [hcoefficient] using h k l hmax hmin u hu hule gHat heval

end CSLibExtTest.ComputerScience.ShiftedSoftmaxRounding
