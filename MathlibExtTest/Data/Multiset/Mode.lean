/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Multiset.Mode

/-!
# Modes of a multiset: tests

Checks of `Multiset.IsMode`, `Multiset.exists_isMode` and `Multiset.IsMode.count_eq`:

* a unique mode: `2` is the mode of `{1, 2, 2, 3}`, while `1` and `3`, which occur once, and `5`,
  which does not occur, are not modes;
* ties: `4` and `8` are both modes of `{4, 4, 8, 8}`, and `IsMode.count_eq` gives them the same
  count `2`, while in `{4, 4, 8}` only `4` is a mode;
* a singleton: `7` is the mode of `{7}`, and `3` is not;
* the empty multiset: no value is a mode of it, so `exists_isMode` needs its nonemptiness
  hypothesis, which `{1, 2, 2, 3}` meets;
* a type other than numbers: `true` is the mode of `{true, true, false}`.
-/

@[expose] public section

open Multiset

namespace MathlibExtTest.Data.Multiset.Mode

/-- `2` is the mode of `{1, 2, 2, 3}`. -/
theorem isMode_two : IsMode ({1, 2, 2, 3} : Multiset ℤ) 2 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ ({1, 2, 2, 3} : Multiset ℤ)
  · revert y; decide
  · rw [count_eq_zero.2 h]; exact Nat.zero_le _

example : ¬ IsMode ({1, 2, 2, 3} : Multiset ℤ) 1 := fun h => absurd (h.2 2) (by decide)
example : ¬ IsMode ({1, 2, 2, 3} : Multiset ℤ) 3 := fun h => absurd (h.2 2) (by decide)
example : ¬ IsMode ({1, 2, 2, 3} : Multiset ℤ) 5 := fun h => absurd h.1 (by decide)

/-- `4` is a mode of `{4, 4, 8, 8}`. -/
theorem isMode_four : IsMode ({4, 4, 8, 8} : Multiset ℤ) 4 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ ({4, 4, 8, 8} : Multiset ℤ)
  · revert y; decide
  · rw [count_eq_zero.2 h]; exact Nat.zero_le _

/-- `8` is a mode of `{4, 4, 8, 8}`. -/
theorem isMode_eight : IsMode ({4, 4, 8, 8} : Multiset ℤ) 8 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ ({4, 4, 8, 8} : Multiset ℤ)
  · revert y; decide
  · rw [count_eq_zero.2 h]; exact Nat.zero_le _

example : ({4, 4, 8, 8} : Multiset ℤ).count 4 = ({4, 4, 8, 8} : Multiset ℤ).count 8 :=
  isMode_four.count_eq isMode_eight
example : ({4, 4, 8, 8} : Multiset ℤ).count 4 = 2 := by decide
example : IsMode ({4, 4, 8} : Multiset ℤ) 4 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ ({4, 4, 8} : Multiset ℤ)
  · revert y; decide
  · rw [count_eq_zero.2 h]; exact Nat.zero_le _
example : ¬ IsMode ({4, 4, 8} : Multiset ℤ) 8 := fun h => absurd (h.2 4) (by decide)

/-- `7` is the mode of `{7}`. -/
theorem isMode_singleton : IsMode ({7} : Multiset ℤ) 7 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ ({7} : Multiset ℤ)
  · revert y; decide
  · rw [count_eq_zero.2 h]; exact Nat.zero_le _

example : ¬ IsMode ({7} : Multiset ℤ) 3 := fun h => absurd h.1 (by decide)

example : ¬ IsMode (0 : Multiset ℤ) 4 := fun h => absurd h.1 (by decide)
example : ¬ ∃ m, IsMode (0 : Multiset ℤ) m := fun ⟨m, h⟩ => notMem_zero m h.1
example : ∃ m, IsMode ({1, 2, 2, 3} : Multiset ℤ) m := exists_isMode (by decide)

example : IsMode ({true, true, false} : Multiset Bool) true := by
  refine ⟨by decide, fun y => ?_⟩
  cases y <;> decide

end MathlibExtTest.Data.Multiset.Mode
