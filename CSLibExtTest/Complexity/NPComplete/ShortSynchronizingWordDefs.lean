/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortSynchronizingWordDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ShortSynchronizingWordInstance) :
    shortSynchronizingWordDec (bitEncode i) = true ↔
      WellFormed i ∧ ShortSynchronizingWordFeasible i := by
  simp [shortSynchronizingWordDec, bitDecode_bitEncode]

/-- Two states, one letter, both states sent to `0`; bound `m`. -/
private abbrev toZero (m : ℕ) : ShortSynchronizingWordInstance := (2, 1, [[0], [0]], m)

/-- Two states, one letter, the states swapped; bound `m`. -/
private abbrev swap (m : ℕ) : ShortSynchronizingWordInstance := (2, 1, [[1], [0]], m)

/-- The one-letter word `0` sends both states to `0`. -/
example : shortSynchronizingWordDec (bitEncode (toZero 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [0], le_rfl, by decide⟩

/-- Words of length at most `1` keep the two states apart under the swap. -/
private theorem swap_infeasible : ¬ ShortSynchronizingWordFeasible (swap 1) := by
  rintro ⟨τ, hlen, hcard⟩
  rcases τ with _ | ⟨a, _ | ⟨b, τ⟩⟩
  · exact absurd hcard (by decide)
  · rw [Subsingleton.elim a 0] at hcard
    exact absurd hcard (by decide)
  · simp at hlen

/-- The decision problem rejects the swap with bound `1`, a well-formed instance. -/
example : WellFormed (swap 1) ∧ shortSynchronizingWordDec (bitEncode (swap 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases hd : shortSynchronizingWordDec (bitEncode (swap 1))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 swap_infeasible

/-- The bound counts letters: with bound `0` only the empty word is allowed, and it leaves both
states in place. -/
example : ¬ ShortSynchronizingWordFeasible (toZero 0) := by
  rintro ⟨τ, hlen, hcard⟩
  have h0 : τ = [] := List.length_eq_zero_iff.1 (by change _ ≤ 0 at hlen; omega)
  subst h0
  exact absurd hcard (by decide)

/-- Entries are read modulo `n`, and a missing row or entry as `0`. -/
example : (automaton ((2, 1, [[3]], 1) : ShortSynchronizingWordInstance)).tr 0 0 = 1 ∧
    (automaton ((2, 1, [[3]], 1) : ShortSynchronizingWordInstance)).tr 1 0 = 0 := by
  decide

/-- Malformed: the table lacks the row of state `1`. That row reads as `0`, so the word `0`
synchronizes and the feasibility predicate alone accepts the instance; `WellFormed` rejects the
missing row. -/
example : ShortSynchronizingWordFeasible ((2, 1, [[0]], 1) : ShortSynchronizingWordInstance) ∧
    shortSynchronizingWordDec
      (bitEncode ((2, 1, [[0]], 1) : ShortSynchronizingWordInstance)) = false := by
  refine ⟨⟨[0], le_rfl, by decide⟩, ?_⟩
  cases hd : shortSynchronizingWordDec
      (bitEncode ((2, 1, [[0]], 1) : ShortSynchronizingWordInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).1 (by unfold WellFormed; decide)

/-- Malformed: an entry `2` that is not a state, and a row with two entries for one letter. -/
example : ¬ WellFormed ((2, 1, [[2], [0]], 1) : ShortSynchronizingWordInstance) ∧
    ¬ WellFormed ((2, 1, [[0, 0], [0]], 1) : ShortSynchronizingWordInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : shortSynchronizingWordDec [true] = false := by
  have h : bitDecode (α := ShortSynchronizingWordInstance) [true] = none := rfl
  simp [shortSynchronizingWordDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord
