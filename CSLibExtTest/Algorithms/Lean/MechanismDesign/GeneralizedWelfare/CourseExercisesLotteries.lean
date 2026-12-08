/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

/-!
# Course, week 9: the rowwise maximizer also beats every lottery rule

`expectedValue_le_chosen` compares deterministic outcome maps. This file proves the averaging
step for randomized rules: with nonnegative type weights, any rule that draws the outcome at
each type from a probability vector has weighted objective at most that of the rowwise
maximizer.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.CourseExercisesLotteries

open Finset CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

variable {α : Type} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {n m : ℕ}

/-- At one type, a probability vector over outcomes averages the objective to at most its
maximum. -/
theorem average_le_chosen (I : Instance α n m) (θ : Fin n) (q : Fin (m + 1) → α)
    (hq : ∀ o, 0 ≤ q o) (hs : ∑ o, q o = 1) :
    ∑ o, q o * objective I θ o ≤ objective I θ (chosen I θ) := by
  calc ∑ o, q o * objective I θ o ≤ ∑ o, q o * objective I θ (chosen I θ) :=
        sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (objective_le_chosen I θ o) (hq o)
    _ = objective I θ (chosen I θ) := by rw [← sum_mul, hs, one_mul]

/-- **Lottery rules.** With nonnegative type weights, every randomized outcome rule `q` (a
probability vector over outcomes at each type) has weighted objective at most that of the
rowwise maximizer. -/
theorem lottery_le_chosen (I : Instance α n m) (hp : ∀ θ, 0 ≤ I.prior θ)
    (q : Fin n → Fin (m + 1) → α) (hq : ∀ θ o, 0 ≤ q θ o) (hs : ∀ θ, ∑ o, q θ o = 1) :
    ∑ θ, I.prior θ * ∑ o, q θ o * objective I θ o ≤
      expectedValue I.prior (objective I) (chosen I) :=
  sum_le_sum fun θ _ =>
    mul_le_mul_of_nonneg_left (average_le_chosen I θ (q θ) (hq θ) (hs θ)) (hp θ)

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.CourseExercisesLotteries
