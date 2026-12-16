/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max

/-!
# Modes of a multiset

A mode of a multiset `s` is a value that occurs in `s` at least as often as any other value. A
nonempty multiset has a mode, and any two of its modes occur in it equally often. A multiset can
have several modes, as `{4, 4, 8, 8}` has `4` and `8`, so being a mode is a predicate rather than a
function.

## Main definitions

* `Multiset.IsMode`: `m` is a mode of `s` when it occurs in `s` and no value occurs in `s` more
  often than `m`.

## Main results

* `Multiset.exists_isMode`: every nonempty multiset has a mode.
* `Multiset.IsMode.count_eq`: two modes of a multiset occur in it equally often.
-/

@[expose] public section

namespace Multiset

variable {α : Type*} [DecidableEq α]

/-- **Mode of a multiset.** `m` is a mode of `s` when it occurs in `s` and no value occurs in `s`
more often than `m`. -/
def IsMode (s : Multiset α) (m : α) : Prop :=
  m ∈ s ∧ ∀ y, s.count y ≤ s.count m

/-- **Nonempty multisets have modes.** Every nonempty multiset has a mode. -/
theorem exists_isMode {s : Multiset α} (hs : s ≠ 0) : ∃ m, s.IsMode m := by
  obtain ⟨m, hm, hmax⟩ := s.toFinset.exists_max_image s.count (toFinset_nonempty.2 hs)
  refine ⟨m, mem_toFinset.1 hm, fun y => ?_⟩
  by_cases hy : y ∈ s
  · exact hmax y (mem_toFinset.2 hy)
  · rw [count_eq_zero.2 hy]
    exact Nat.zero_le _

/-- **Modes have equal frequencies.** Two modes of a multiset occur in it equally often. -/
theorem IsMode.count_eq {s : Multiset α} {m m' : α} (h : s.IsMode m) (h' : s.IsMode m') :
    s.count m = s.count m' :=
  le_antisymm (h'.2 m) (h.2 m')

end Multiset
