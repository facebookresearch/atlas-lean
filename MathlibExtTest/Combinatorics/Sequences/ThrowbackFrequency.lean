/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Sequences.ThrowbackFrequency

/-!
# A delayed first occurrence in a throwback sequence

Swapping the first and fifth positive integers puts the value one beyond its throwback position.
-/

namespace MetaMathlibExt.throwbackSequence_limiting_frequency_ne_zero

private def delayedMinimum (i : ℕ) : ℕ := Equiv.swap 0 4 i + 1

/-- One first leads at time five and then leads at times seven and nine. -/
example : ((Finset.range 10).filter fun k => throwbackSequence delayedMinimum k = 1) =
    {5, 7, 9} := by decide

/-- The delayed minimum has a nonzero limiting frequency. -/
example : ∃ c : ℝ, c ≠ 0 ∧ Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter fun k =>
      throwbackSequence delayedMinimum k = 1).card : ℝ) / N) Filter.atTop (nhds c) := by
  simpa [delayedMinimum] using throwbackSequence_limiting_frequency_ne_zero delayedMinimum
    (fun _ => Nat.succ_pos _) (Nat.succ_injective.comp (Equiv.swap 0 4).injective) 4

end MetaMathlibExt.throwbackSequence_limiting_frequency_ne_zero

namespace MetaMathlibExt.throwbackSequence_limiting_frequency

private def oddInput (i : ℕ) : ℕ := 2 * i + 1

/-- Among the first thirty leaders, three occurs at times 1, 7, 13, 19 and 25. -/
example : ((Finset.range 30).filter fun k => throwbackSequence oddInput k = 3) =
    {1, 7, 13, 19, 25} := by decide

attribute [local irreducible] throwbackSequence

/-- The missing values zero and two contribute no factors. Only one is below three,
so the frequency is `(1 / 3) * (1 / 2) = 1 / 6`. -/
example : Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter fun k =>
      throwbackSequence oddInput k = 3).card : ℝ) / N) Filter.atTop (nhds (1 / 6)) := by
  classical
  have hp (i : ℕ) : 0 < oddInput i := by unfold oddInput; omega
  have hi : Function.Injective oddInput := by intro i j hij; unfold oddInput at hij; omega
  have h0 : 0 ∉ Set.range oddInput := by rintro ⟨i, he⟩; exact (hp i).ne' he
  have h1 : 1 ∈ Set.range oddInput := ⟨0, rfl⟩
  have h2 : 2 ∉ Set.range oddInput := by rintro ⟨i, he⟩; unfold oddInput at he; omega
  have c1 : Set.ncard {i | oddInput i < 1} = 0 := by
    rw [show {i | oddInput i < 1} = ∅ by ext i; simp [oddInput]]
    exact Set.ncard_empty ℕ
  have c3 : Set.ncard {i | oddInput i < 3} = 1 := by
    rw [show {i | oddInput i < 3} = {0} by ext i; simp [oddInput]; omega]
    exact Set.ncard_singleton 0
  have h := throwbackSequence_limiting_frequency oddInput hp hi 1
  rw [show oddInput 1 = 3 by rfl, c3] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, ite_eq_right h0, ite_eq_left h1,
    ite_eq_right h2, c1] at h
  norm_num at h
  exact h

end MetaMathlibExt.throwbackSequence_limiting_frequency
