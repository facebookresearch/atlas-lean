/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShuffleOfSeveralStringsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShuffleOfSeveralStrings

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : ShuffleOfSeveralStringsInstance) :
    shuffleOfSeveralStringsDec (bitEncode i) = true ↔
      ShuffleOfSeveralStringsFeasible i := by
  simp [shuffleOfSeveralStringsDec, bitDecode_bitEncode]

/-- A shuffle of `u` and `v` has length `|u| + |v|`. -/
private theorem isShuffle_length {u v w : List ℕ} (h : Cslib.Language.IsShuffle u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp [ih]; omega
  | right _ _ ih => simp [ih]; omega

/-- The empty word is the only member of `1`, the language `{ε}`. -/
private theorem mem_one {w : List ℕ} : w ∈ (1 : Language ℕ) ↔ w = [] := Language.mem_one w

/-- `2 1` is a shuffle of `1` and `2`: take `2` from the second string, then `1`. -/
private theorem two_one_mem : [2, 1] ∈ shuffleAll [[1], [2]] := by
  refine Cslib.Language.mem_shuffle.2 ⟨[1], rfl, [2], ?_, .right 2 (.left 1 .nil)⟩
  exact Cslib.Language.mem_shuffle.2 ⟨[2], rfl, [], mem_one.2 rfl, .left 2 .nil⟩

/-- The decision problem accepts `2 1` as a shuffle of `1` and `2`. -/
example : shuffleOfSeveralStringsDec
    (bitEncode (([[1], [2]], [2, 1]) : ShuffleOfSeveralStringsInstance)) = true :=
  (dec_bitEncode _).2 two_one_mem

/-- Every shuffle of `1` and `2` has length `2`, so `1` alone is not one. -/
private theorem one_infeasible :
    ¬ ShuffleOfSeveralStringsFeasible (([[1], [2]], [1]) : ShuffleOfSeveralStringsInstance) := by
  intro h
  obtain ⟨u, hu, v, hv, hs⟩ := Cslib.Language.mem_shuffle.1 h
  obtain ⟨u', hu', v', hv', hs'⟩ := Cslib.Language.mem_shuffle.1 hv
  change u = [1] at hu
  change u' = [2] at hu'
  subst hu hu'
  change v' ∈ (1 : Language ℕ) at hv'
  rw [mem_one] at hv'
  subst hv'
  change Cslib.Language.IsShuffle [1] v [1] at hs
  have h1 := isShuffle_length hs
  have h2 := isShuffle_length hs'
  simp only [List.length_cons, List.length_nil] at h1 h2
  omega

/-- The decision problem rejects `1` as a shuffle of `1` and `2`. -/
example : shuffleOfSeveralStringsDec
    (bitEncode (([[1], [2]], [1]) : ShuffleOfSeveralStringsInstance)) = false := by
  cases hd : shuffleOfSeveralStringsDec
      (bitEncode (([[1], [2]], [1]) : ShuffleOfSeveralStringsInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd) one_infeasible

/-- A shuffle keeps the order inside each string: with the single string `2 1`, the word `1 2`
is not a shuffle. -/
example : ¬ ShuffleOfSeveralStringsFeasible
    (([[2, 1]], [1, 2]) : ShuffleOfSeveralStringsInstance) := by
  intro h
  obtain ⟨u, hu, v, hv, hs⟩ := Cslib.Language.mem_shuffle.1 h
  change u = [2, 1] at hu
  change v ∈ (1 : Language ℕ) at hv
  rw [mem_one] at hv
  subst hu hv
  cases hs

/-- With no strings the shuffle is `{ε}`: only the empty word qualifies. -/
example : ShuffleOfSeveralStringsFeasible (([], []) : ShuffleOfSeveralStringsInstance) ∧
    ¬ ShuffleOfSeveralStringsFeasible (([], [0]) : ShuffleOfSeveralStringsInstance) :=
  ⟨mem_one.2 rfl, fun h => by simp [ShuffleOfSeveralStringsFeasible, shuffleAll] at h⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : shuffleOfSeveralStringsDec [true] = false := by
  have h : bitDecode (α := ShuffleOfSeveralStringsInstance) [true] = none := rfl
  simp [shuffleOfSeveralStringsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShuffleOfSeveralStrings
