/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MaximumEdgeBicliqueInstance) :
    maximumEdgeBicliqueDec (bitEncode i) = true ↔ WellFormed i ∧ MaximumEdgeBicliqueFeasible i := by
  simp [maximumEdgeBicliqueDec, bitDecode_bitEncode]

/-- One edge between sides of one vertex each, with bound `1`. -/
private abbrev one : MaximumEdgeBicliqueInstance := (1, 1, [(0, 0)], 1)

/-- A perfect matching between sides of two vertices each, with bound `2`. -/
private abbrev matching2 : MaximumEdgeBicliqueInstance := (2, 2, [(0, 0), (1, 1)], 2)

/-- A biclique with two edges in a perfect matching would need a vertex with two neighbours. -/
private theorem matching2_not_feasible : ¬ MaximumEdgeBicliqueFeasible matching2 := by
  rintro ⟨A, B, hAB, hK⟩
  have key : ∀ (A B : Finset (Fin 2)), (∀ a ∈ A, ∀ b ∈ B, ((a : ℕ), (b : ℕ)) ∈ [(0, 0), (1, 1)]) →
      A.card * B.card < 2 := by
    decide
  exact absurd hK (Nat.not_le.2 (key A B hAB))

/-- The decision problem accepts the single edge with bound `1`. -/
example : maximumEdgeBicliqueDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Finset.univ, Finset.univ,
    fun a _ b _ => by simp [Subsingleton.elim a 0, Subsingleton.elim b 0], by simp⟩

/-- It rejects a perfect matching on two plus two vertices with bound `2`: every biclique has one
edge. -/
example : WellFormed matching2 ∧ maximumEdgeBicliqueDec (bitEncode matching2) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [maximumEdgeBicliqueDec, bitDecode_bitEncode, matching2_not_feasible]⟩

/-- It rejects a malformed feasible instance: an extra edge `(5, 5)` out of range does not affect
the biclique on the in-range edge, and only the range check rejects it. -/
example : MaximumEdgeBicliqueFeasible ((1, 1, [(0, 0), (5, 5)], 1) : MaximumEdgeBicliqueInstance) ∧
    maximumEdgeBicliqueDec
      (bitEncode ((1, 1, [(0, 0), (5, 5)], 1) : MaximumEdgeBicliqueInstance)) = false := by
  have hw : ¬ WellFormed ((1, 1, [(0, 0), (5, 5)], 1) : MaximumEdgeBicliqueInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨Finset.univ, Finset.univ, fun a _ b _ => by
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0], by simp⟩, by
    simp [maximumEdgeBicliqueDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed ((1, 1, [(0, 0)], 0) : MaximumEdgeBicliqueInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumEdgeBicliqueDec [true] = false := by
  have h : bitDecode (α := MaximumEdgeBicliqueInstance) [true] = none := rfl
  simp [maximumEdgeBicliqueDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique
