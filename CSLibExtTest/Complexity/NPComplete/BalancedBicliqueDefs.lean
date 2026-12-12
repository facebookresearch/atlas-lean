/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BalancedBicliqueDefs

namespace MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BalancedBicliqueInstance) :
    balancedBicliqueDec (bitEncode i) = true ↔ WellFormed i ∧ BalancedBicliqueFeasible i := by
  simp [balancedBicliqueDec, bitDecode_bitEncode]

/-- The edge `0 - 1` is a balanced biclique with sides `{0}` and `{1}`. -/
example :
    balancedBicliqueDec (bitEncode ((2, [(0, 1)], 1) : BalancedBicliqueInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {0}, {1}, rfl, rfl, by decide,
    fun a ha b hb => by
      simp only [Finset.mem_singleton] at ha hb
      subst ha hb
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

/-- Without edges no two vertices are adjacent, so there is no biclique with sides of size
`1`. -/
example :
    WellFormed ((2, [], 1) : BalancedBicliqueInstance) ∧
      balancedBicliqueDec (bitEncode ((2, [], 1) : BalancedBicliqueInstance)) = false := by
  have hf : ¬ BalancedBicliqueFeasible ((2, [], 1) : BalancedBicliqueInstance) := by
    rintro ⟨A, B, hA, hB, -, h⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hA]; exact Nat.one_pos)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [hB]; exact Nat.one_pos)
    simpa [Graph, Cslib.Complexity.Karp.edgeGraph] using h a ha b hb
  exact ⟨by unfold WellFormed; decide, by simp [balancedBicliqueDec, bitDecode_bitEncode, hf]⟩

/-- Listing an undirected edge in both directions is malformed. -/
example :
    balancedBicliqueDec
      (bitEncode ((2, [(0, 1), (1, 0)], 1) : BalancedBicliqueInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : BalancedBicliqueInstance) := by
    unfold WellFormed; decide
  simp [balancedBicliqueDec, bitDecode_bitEncode, hw]

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : BalancedBicliqueInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : balancedBicliqueDec [true] = false := by
  have h : bitDecode (α := BalancedBicliqueInstance) [true] = none := rfl
  simp [balancedBicliqueDec, h]

end MetaMathlibExt.Complexity.NPComplete.BalancedBiclique
