/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IteratedShuffleMembershipDefs
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ShuffleOfSeveralStrings (shuffleAll)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IteratedShuffleMembershipInstance) :
    iteratedShuffleMembershipDec (bitEncode i) = true ↔
      WellFormed i ∧ IteratedShuffleMembershipFeasible i := by
  simp [iteratedShuffleMembershipDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := IteratedShuffleMembershipInstance

/-- A shuffle has the combined length of its two parts. -/
private theorem isShuffle_length {u v w : List ℕ} (h : Cslib.Language.IsShuffle u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left a _ ih => simp [ih]; omega
  | right a _ ih => simp [ih]; omega

/-- Every word in the shuffle of `m` copies of `u` has length `m · |u|`. -/
private theorem length_of_mem (u : List ℕ) : ∀ (m : ℕ) (w : List ℕ),
    w ∈ shuffleAll (List.replicate m u) → w.length = m * u.length
  | 0, w, h => by
    have : w = [] := (Language.mem_one w).1 h
    simp [this]
  | m + 1, w, h => by
    obtain ⟨a, ha, b, hb, hs⟩ := Cslib.Language.mem_shuffle.1 h
    have ha' : a = u := ha
    rw [isShuffle_length hs, ha', length_of_mem u m b hb]
    ring

/-- `0101` with `u = 01`: two copies of `01`. -/
private abbrev yes : IteratedShuffleMembershipInstance := ([0, 1, 0, 1], [0, 1])

/-- `0` with `u = 01`: odd length. -/
private abbrev no : IteratedShuffleMembershipInstance := ([0], [0, 1])

/-- `0101` interleaves `01` with a shuffle of `01` and the empty word. -/
private theorem yes_feasible : IteratedShuffleMembershipFeasible yes := by
  refine ⟨2, Cslib.Language.mem_shuffle.2 ⟨[0, 1], rfl, [0, 1], ?_, ?_⟩⟩
  · exact Cslib.Language.mem_shuffle.2 ⟨[0, 1], rfl, [], (Language.mem_one _).2 rfl,
      .left 0 (.left 1 .nil)⟩
  · exact .left 0 (.left 1 (.right 0 (.right 1 .nil)))

/-- The decision problem accepts `yes`. -/
example : iteratedShuffleMembershipDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- Every member of the iterated shuffle of `01` has even length, and `0` does not. -/
private theorem no_infeasible : ¬ IteratedShuffleMembershipFeasible no := by
  rintro ⟨m, h⟩
  have := length_of_mem _ m _ h
  simp at this
  omega

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ iteratedShuffleMembershipDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [iteratedShuffleMembershipDec, bitDecode_bitEncode, no_infeasible]⟩

/-- Zero copies: the empty word is in the iterated shuffle of any `u`. -/
example : iteratedShuffleMembershipDec (bitEncode (([], [2, 1]) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 0, (Language.mem_one _).2 rfl⟩

/-- The letter `3` lies outside `{0, 1, 2}`: `w = u = 3` is one copy of `u`, so the instance is
feasible, but it is malformed. -/
example : IteratedShuffleMembershipFeasible ([3], [3]) ∧
    iteratedShuffleMembershipDec (bitEncode (([3], [3]) : Inst)) = false := by
  have hw : ¬ WellFormed (([3], [3]) : Inst) := by unfold WellFormed; decide
  refine ⟨⟨1, Cslib.Language.mem_shuffle.2 ⟨[3], rfl, [], (Language.mem_one _).2 rfl,
    .left 3 .nil⟩⟩, by simp [iteratedShuffleMembershipDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : iteratedShuffleMembershipDec [true] = false := by
  have h : bitDecode (α := IteratedShuffleMembershipInstance) [true] = none := rfl
  simp [iteratedShuffleMembershipDec, h]

end MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership
