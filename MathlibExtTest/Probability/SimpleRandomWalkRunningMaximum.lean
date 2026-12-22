/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SimpleRandomWalkRunningMaximum

/-!
# Tests for the path facts of the running maximum

The examples evaluate the walk, its running maximum and its first passage time on the path
`+1, -1, +1, -1, …`, use the bounds and the passage-time criterion
on it, state the passage-time criterion as an equality of events, and show the stopping-time
property for the natural filtration of the walk.
-/

namespace MathlibExtTest.Probability.SimpleRandomWalkRunningMaximum

open MeasureTheory ProbabilityTheory ProbabilityTheory.SimpleRandomWalkMaximum

/-- Alternating steps: up at even times, down at odd times. -/
private def steps : ℕ → Unit → ℤ := fun i _ => if i % 2 = 0 then 1 else -1

private lemma steps_pm (i : ℕ) : steps i () = 1 ∨ steps i () = -1 := by
  unfold steps; split_ifs <;> simp

-- The positions `S₀, …, S₄` are `0, 1, 0, 1, 0`.
example : (List.range 5).map (fun k => walkPosition steps k ()) = [0, 1, 0, 1, 0] := by
  decide

example : (List.range 5).map (fun k => runningMaximum steps k ()) = [0, 1, 1, 1, 1] := by
  decide

-- The maximum stays below the horizon and above the current position.
example (n : ℕ) : max 0 (walkPosition steps n ()) ≤ runningMaximum steps n () ∧
    runningMaximum steps n () ≤ n :=
  ⟨max_zero_walkPosition_le_runningMaximum n, runningMaximum_le steps_pm n⟩

-- Level one is reached by time one, and level two is not reached by time four.
example : firstPassageTime steps ⟨1, by decide⟩ () ≤ (1 : ℕ) :=
  (firstPassageTime_le_iff steps_pm ⟨1, by decide⟩ 1).2 (by decide)

example : ¬ firstPassageTime steps ⟨2, by decide⟩ () ≤ (4 : ℕ) := by
  rw [firstPassageTime_le_iff steps_pm]
  decide

-- A finite passage time to level one is odd.
example {k : ℕ} (hk : firstPassageTime steps ⟨1, by decide⟩ () = k) : (k : ℤ) ≡ 1 [ZMOD 2] :=
  (le_and_modEq_of_firstPassageTime_eq steps_pm ⟨1, by decide⟩ hk).2

-- The parity and range of the position, at time three.
example : walkPosition steps 3 () ≡ 3 [ZMOD 2] ∧ |walkPosition steps 3 ()| ≤ 3 :=
  ⟨walkPosition_modEq steps_pm 3, abs_walkPosition_le steps_pm 3⟩

-- The running maximum increases at time one, when the walk reaches level one, and not at time two.
example : runningMaximum steps 1 () - runningMaximum steps 0 () = 1 := by decide

example : runningMaximum steps 2 () - runningMaximum steps 1 () = 0 := by decide

section Events

variable {Ω : Type*} (X : ℕ → Ω → ℤ)

-- The passage-time criterion as an equality of events, for walks with `±1` steps everywhere.
example (hX : ∀ i ω, X i ω = 1 ∨ X i ω = -1) (a : {z : ℤ // 0 < z}) (n : ℕ) :
    {ω | firstPassageTime X a ω ≤ n} = {ω | a.1 ≤ runningMaximum X n ω} := by
  ext ω
  exact firstPassageTime_le_iff (hX · ω) a n

-- The first passage time is a stopping time for the natural filtration of the walk.
example [MeasurableSpace Ω] (hMeas : ∀ i, Measurable (X i)) (a : {z : ℤ // 0 < z}) :
    IsStoppingTime
      (Filtration.natural (walkPosition X) fun n =>
        (Finset.measurable_sum (Finset.range n) fun i _ => hMeas i).stronglyMeasurable)
      (firstPassageTime X a) := by
  refine isStoppingTime_firstPassageTime (fun i => ?_) a
  have hS (j : ℕ) (hj : j ≤ i + 1) :
      Measurable[(Filtration.natural (walkPosition X) fun n =>
        (Finset.measurable_sum (Finset.range n) fun i _ => hMeas i).stronglyMeasurable)
          (i + 1)] (walkPosition X j) :=
    (measurable_iff_comap_le.2 le_rfl).mono (le_iSup₂_of_le j hj le_rfl) le_rfl
  have hstep : X i = fun ω => walkPosition X (i + 1) ω - walkPosition X i ω := by
    funext ω
    rw [walkPosition_add_one]
    ring
  rw [hstep]
  exact (hS (i + 1) le_rfl).sub (hS i (Nat.le_succ i))

end Events

end MathlibExtTest.Probability.SimpleRandomWalkRunningMaximum
