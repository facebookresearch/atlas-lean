/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PyramidSolitaireDefs

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PyramidSolitaireInstance) :
    pyramidSolitaireDec (bitEncode i) = true ↔ WellFormed i ∧ PyramidSolitaireFeasible i := by
  simp [pyramidSolitaireDec, bitDecode_bitEncode]

/-- One rank: a one-card pyramid `(1, 0)` and the stock `(1, 1), (1, 2), (1, 3)`. -/
private abbrev single : PyramidSolitaireInstance := (1, [[(1, 0)]], [(1, 1), (1, 2), (1, 3)])

/-- With an odd `k` the rank `k` is a King; other ranks match when they sum to `k`; with an even
`k` ranks match when they sum to `k + 1`. -/
example : IsKing ((3, [], []) : PyramidSolitaireInstance) 3 ∧
    Matches ((3, [], []) : PyramidSolitaireInstance) 1 2 ∧
    Matches ((2, [], []) : PyramidSolitaireInstance) 1 2 ∧
    ¬ IsKing ((2, [], []) : PyramidSolitaireInstance) 2 := by
  unfold IsKing Matches; decide

/-- A card of the second layer is exposed once both cards above it are gone. -/
example : ¬ Exposed {(0, 0), (1, 0)} (1, 0) ∧ Exposed {(1, 0)} (1, 0) := by
  unfold Exposed; decide

/-- `single` is the whole one-rank deck. -/
private theorem single_wellFormed : WellFormed single := by
  unfold WellFormed layers; decide

/-- Remove the pyramid King, then discard the three stock cards. -/
private theorem single_feasible : PyramidSolitaireFeasible single := by
  have hpos : positions single = {(0, 0)} := by decide
  have hk : Move single (positions single, 0) (∅, 0) := by
    have := Move.king (i := single) (R := positions single) (t := 0) (x := (0, 0))
      (by rw [hpos]; simp) (Or.inl rfl)
      (by unfold IsKing card; decide) (by decide)
    rw [hpos, Finset.erase_singleton] at this
    rw [hpos]
    exact this
  have d : ∀ t, t < 3 → Move single (∅, t) (∅, t + 1) := fun t ht => Move.discard ht
  exact .tail (.tail (.tail (.single hk) (d 0 (by decide))) (d 1 (by decide))) (d 2 (by decide))

/-- The decision problem accepts `single`. -/
example : pyramidSolitaireDec (bitEncode single) = true :=
  (dec_bitEncode _).2 ⟨single_wellFormed, single_feasible⟩

/-- Malformed: only two of the four one-rank cards, though the game is still won. -/
example : PyramidSolitaireFeasible ((1, [[(1, 0)]], [(1, 1)]) : PyramidSolitaireInstance) ∧
    ¬ WellFormed ((1, [[(1, 0)]], [(1, 1)]) : PyramidSolitaireInstance) := by
  refine ⟨?_, by unfold WellFormed layers; decide⟩
  have hpos : positions ((1, [[(1, 0)]], [(1, 1)]) : PyramidSolitaireInstance) = {(0, 0)} := by
    decide
  have hk : Move ((1, [[(1, 0)]], [(1, 1)]) : PyramidSolitaireInstance)
      (positions ((1, [[(1, 0)]], [(1, 1)]) : PyramidSolitaireInstance), 0) (∅, 0) := by
    have := Move.king (i := ((1, [[(1, 0)]], [(1, 1)]) : PyramidSolitaireInstance))
      (R := positions ((1, [[(1, 0)]], [(1, 1)]) : PyramidSolitaireInstance)) (t := 0)
      (x := (0, 0)) (by rw [hpos]; simp) (Or.inl rfl) (by unfold IsKing card; decide) (by decide)
    rw [hpos, Finset.erase_singleton] at this
    rw [hpos]
    exact this
  exact .tail (.single hk) (Move.discard (by decide))

/-- Malformed: a first layer of two cards in a one-layer pyramid, or a suit `4`. -/
example : ¬ WellFormed ((1, [[(1, 0), (1, 1)]], [(1, 2), (1, 3)]) : PyramidSolitaireInstance) ∧
    ¬ WellFormed ((1, [[(1, 4)]], [(1, 1), (1, 2), (1, 3)]) : PyramidSolitaireInstance) := by
  unfold WellFormed layers; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : pyramidSolitaireDec [true] = false := by
  have h : bitDecode (α := PyramidSolitaireInstance) [true] = none := rfl
  simp [pyramidSolitaireDec, h]

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
