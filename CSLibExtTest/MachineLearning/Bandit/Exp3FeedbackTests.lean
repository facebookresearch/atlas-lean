/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp3Feedback

/-! Import-client tests for `CSLibExt.MachineLearning.Bandit.Exp3Feedback`. -/

namespace CSLibExtTest.Exp3Feedback

open Cslib.MachineLearning.Bandit.Adversarial

/-- Unbiasedness with probabilities `(1/4, 3/4)` and rewards `(3/4, 1/3)`, arm `0`. -/
example : ∑ a, (![1 / 4, 3 / 4] : Fin 2 → ℝ) a *
    importanceWeight 0 ![3 / 4, 1 / 3] ![1 / 4, 3 / 4] a = 3 / 4 :=
  sum_mul_importanceWeight (p := ![1 / 4, 3 / 4]) (x := ![3 / 4, 1 / 3]) 0 (by norm_num)

/-- Bias when an arm is never sampled: the mean estimate is `0`, not the reward `1`. -/
example : ∑ a, (![1, 0] : Fin 2 → ℝ) a * importanceWeight 1 ![0, 1] ![1, 0] a = 0 :=
  sum_mul_importanceWeight_of_eq_zero (p := ![1, 0]) (x := ![0, 1]) 1 (by simp)

/-- Four arms, reward `3 / 4` on the played arm: estimate `3`. -/
example (γ : ℝ) : exp3Est γ 1 (fun _ => ((2 : Fin 4), 3 / 4)) 2 = 3 := by
  rw [exp3Est_one]; norm_num

/-- Every unplayed arm: estimate `0`. -/
example (γ : ℝ) : exp3Est γ 1 (fun _ => ((2 : Fin 4), 3 / 4)) 0 = 0 := by
  rw [exp3Est_one]; simp

/-- The estimate is not the reward. -/
example (γ : ℝ) : exp3Est γ 1 (fun _ => ((2 : Fin 4), 3 / 4)) 2 ≠ 3 / 4 := by
  rw [exp3Est_one]; norm_num

/-- The native first branch of the Exp3 bound, at `γ = 1`, is available to clients. -/
example (T : ℕ) (x : Fin T → Fin 3 → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3 ⟨1, one_pos, le_rfl⟩) x ≤
      (Real.exp 1 - 1) * 1 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ t, x t i) +
        3 * Real.log 3 / 1 := by
  simpa using (regret_exp3_le (k := 3) T).1 ⟨1, one_pos, le_rfl⟩ x hx

/-- Native unbiasedness of the cumulative estimates, over a whole run. -/
example (γ : Set.Ioc (0 : ℝ) 1) {T : ℕ} (x : Fin T → Fin 3 → ℝ) (j : Fin 3) :
    (actionLaw (exp3 γ) x).expect (fun a ↦ exp3Est γ T (history x a) j) = ∑ t, x t j :=
  expect_exp3Est γ x j

/-- Four arms: first-round probability `1 / 4` for the policy itself. -/
example (γ : Set.Ioc (0 : ℝ) 1) (h : Fin 0 → Fin 4 × ℝ) : (exp3 γ 0 h 3).toReal = 1 / 4 := by
  rw [exp3_zero_apply_toReal]; norm_num

/-- The native Exp3 guarantee is available to clients unchanged. -/
example (T : ℕ) : ∃ γ : Set.Ioc (0 : ℝ) 1, ∀ x : Fin T → Fin 3 → ℝ,
    (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      regret (exp3 γ) x ≤ 2 * Real.sqrt ((Real.exp 1 - 1) * T * 3 * Real.log 3) := by
  simpa using (regret_exp3_le (k := 3) T).2

open SameFeedback in
example : ¬∃ f : (Fin 1 → Fin 2 × ℝ) → ℝ, f (history xTab playZero) = pathRegret xTab playZero ∧
    f (history yTab playZero) = pathRegret yTab playZero := not_exists_regret_of_feedback

/-- Two rounds: the tables agree on arm `0` in round one and differ everywhere else. -/
example (π : Policy 2) :
    actionLaw π ![![1 / 2, 0], ![0, 1]] ![0, 1] = actionLaw π ![![1 / 2, 1], ![1, 0]] ![0, 1] :=
  SameFeedback.actionLaw_eq_of_feedback π ![![1 / 2, 0], ![0, 1]] ![![1 / 2, 1], ![1, 0]]
    (by simp) ![0, 1] rfl

end CSLibExtTest.Exp3Feedback
