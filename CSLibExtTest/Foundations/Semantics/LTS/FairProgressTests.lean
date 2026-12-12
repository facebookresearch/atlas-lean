/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.FairProgress

/-!
# Tests for progress under weak fairness by a variant function

A countdown: label `true` decrements a positive counter and label `false` leaves it unchanged.
In a weakly fair execution for `{true}` that idles forever with `false`, the counter must reach
`0`, by the variant `n ↦ n`. The execution that counts down from `5` and then idles is weakly
fair, and the lemma finds the time at which it reaches `0`.
-/

namespace Cslib.LTS.FairProgressTests

private def countdown : LTS ℕ Bool :=
  ⟨fun s label t => if label then 0 < s ∧ t = s - 1 else t = s⟩

private def decrement : Set Bool := {true}

private theorem decrement_enabled_iff (s : ℕ) :
    countdown.ActionClassEnabled decrement s ↔ 0 < s := by
  constructor
  · rintro ⟨label, hlabel, t, hstep⟩
    change label = true at hlabel
    subst label
    exact hstep.1
  · intro hs
    exact ⟨true, rfl, s - 1, hs, rfl⟩

-- In every weakly fair execution, the counter reaches `0`.
example {states : ωSequence ℕ} {labels : ωSequence Bool}
    (hex : countdown.OmegaExecution states labels) (hfair : hex.WeaklyFair decrement) :
    ∃ n, states n = 0 := by
  by_cases h0 : states 0 = 0
  · exact ⟨0, h0⟩
  obtain ⟨n, -, hn⟩ := hfair.exists_of_variant (P := fun n => states n ≠ 0)
    (Q := fun n => states n = 0) (μ := fun n => states n) (t := 0) h0
    (fun n _ hP => (decrement_enabled_iff _).mpr (Nat.pos_of_ne_zero hP))
    (fun n _ hP => by
      have hstep : if labels n then 0 < states n ∧ states (n + 1) = states n - 1
          else states (n + 1) = states n := hex n
      by_cases hz : states (n + 1) = 0
      · exact Or.inl hz
      · refine Or.inr ⟨hz, ?_, fun hl => ?_⟩
        · cases hlab : labels n <;> simp [hlab] at hstep <;> omega
        · change labels n = true at hl
          simp [hl] at hstep
          omega)
  exact ⟨n, hn⟩

private def fromFive : ωSequence ℕ := ⟨fun n => 5 - n⟩

private def fromFiveLabels : ωSequence Bool := ⟨fun n => decide (n < 5)⟩

private theorem fromFive_execution : countdown.OmegaExecution fromFive fromFiveLabels := by
  intro n
  change if decide (n < 5) then 0 < 5 - n ∧ 5 - (n + 1) = 5 - n - 1 else 5 - (n + 1) = 5 - n
  by_cases h : n < 5
  · simp [h]; omega
  · simp [h]; omega

-- Counting down from `5` and then idling is weakly fair, and the counter reaches `0`.
example : ∃ n ≥ 0, fromFive n = 0 := by
  have hfair : fromFive_execution.WeaklyFair decrement := by
    rintro ⟨start, henabled⟩
    have h := (decrement_enabled_iff _).mp (henabled (start + 5) (by omega))
    change 0 < 5 - (start + 5) at h
    omega
  exact hfair.exists_of_variant (P := fun n => fromFive n ≠ 0) (Q := fun n => fromFive n = 0)
    (μ := fun n => fromFive n) (t := 0) (by decide)
    (fun n _ hP => (decrement_enabled_iff _).mpr (Nat.pos_of_ne_zero hP))
    (fun n _ _ => by
      change 5 - (n + 1) = 0 ∨ (5 - (n + 1) ≠ 0 ∧ 5 - (n + 1) ≤ 5 - n ∧
        (decide (n < 5) ∈ decrement → 5 - (n + 1) < 5 - n))
      by_cases h : n < 4
      · refine Or.inr ⟨by omega, by omega, fun _ => by omega⟩
      · exact Or.inl (by omega))

end Cslib.LTS.FairProgressTests
