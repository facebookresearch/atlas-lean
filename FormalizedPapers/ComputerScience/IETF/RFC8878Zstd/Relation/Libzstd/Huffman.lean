/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.HuffmanProps
import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Model.Libzstd.Huffman

/-!
# Relation: libzstd `HUF_readStats` against the specification

`readStatsWeights_spec`: when libzstd accepts decoded weights with a table log of at most 11,
the specification accepts them with the same `Max_Number_of_Bits` and code lengths.
`readStatsWeights_complete`: libzstd accepts every specification-valid weight list, with the
same table log and code lengths. The two agree exactly below 12 bits.

`readStatsWeights_accepts_12`: **divergence.** libzstd's limit is `hufTableLogMax = 12`, so
it accepts a tree whose longest code is 12 bits, which §4.2.1 ("This specification limits the
maximum code length to 11 bits") rejects.
-/

namespace Rfc8878Zstd.Relation.LibzstdHuffman

open Rfc8878Zstd Rfc8878Zstd.Spec Rfc8878Zstd.Libzstd

theorem halfPow_eq (w : Nat) : halfPow w = weightValue w := by
  unfold halfPow weightValue
  by_cases h : w = 0
  · rw [iteT h, h]
  · rw [iteF h]
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.add_sub_cancel]

theorem total_eq (ws : List Nat) : (ws.map halfPow).foldr (· + ·) 0 = weightTotal ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.foldr_cons, ih, halfPow_eq, weightTotal_cons]

/-- **libzstd weights within the specification's limit are the specification's.** -/
theorem readStatsWeights_spec (ws : List Nat) (tl n : Nat) (all : List Nat)
    (h : readStatsWeights ws = .ok (tl, n, all)) (h11 : tl ≤ huffmanMaxBits) :
    weightsToBits ws = some (tl, all.map (fun w => if w = 0 then 0 else tl + 1 - w)) := by
  unfold readStatsWeights at h
  by_cases h1 : hufHwSize ≤ ws.length
  · rw [iteT h1] at h; cases h
  rw [iteF h1] at h
  by_cases h2 : ws.any (fun w => decide (hufTableLogMax < w)) = true
  · rw [iteT h2] at h; cases h
  rw [iteF h2] at h
  try dsimp only at h
  rw [total_eq] at h
  by_cases h3 : weightTotal ws = 0
  · rw [iteT h3] at h; cases h
  rw [iteF h3] at h
  by_cases h4 : hufTableLogMax < Nat.log2 (weightTotal ws) + 1
  · rw [iteT h4] at h; cases h
  rw [iteF h4] at h
  try dsimp only at h
  by_cases h5 : 2 ^ Nat.log2 (2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws) ≠
      2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws
  · rw [iteT h5] at h; cases h
  rw [iteF h5] at h
  try dsimp only at h
  by_cases h6 :
      (ws ++ [Nat.log2 (2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws) + 1]).count 1 < 2 ∨
      (ws ++ [Nat.log2 (2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws) + 1]).count 1 % 2 = 1
  · rw [iteT h6] at h; cases h
  rw [iteF h6] at h
  cases h
  have hc : 2 ≤
      (ws ++ [Nat.log2 (2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws) + 1]).count 1 := by
    apply Nat.le_of_not_lt; intro hh; exact h6 (Or.inl hh)
  clear h6
  have hmem : 1 ∈ ws ++ [Nat.log2 (2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws) + 1] :=
    List.count_pos_iff.mp (by omega)
  have hbl : bitLength (weightTotal ws) = Nat.log2 (weightTotal ws) + 1 := by
    unfold bitLength; rw [iteF h3]
  unfold weightsToBits
  rw [iteF (show ¬ 255 < ws.length by unfold hufHwSize at h1; omega)]
  try dsimp only
  rw [iteF h3, hbl, iteF h5]
  try dsimp only
  rw [iteF (fun hh => hh hmem),
    iteF (show ¬ huffmanMaxBits < Nat.log2 (weightTotal ws) + 1 by omega)]

/-- The fields of an accepted specification decoding. -/
theorem weightsToBits_some {ws : List Nat} {m : Nat} {bs : List Nat}
    (h : weightsToBits ws = some (m, bs)) :
    ws.length ≤ 255 ∧ weightTotal ws ≠ 0 ∧ m = Nat.log2 (weightTotal ws) + 1 ∧
      2 ^ Nat.log2 (2 ^ m - weightTotal ws) = 2 ^ m - weightTotal ws ∧
      1 ∈ ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1] ∧ m ≤ huffmanMaxBits ∧
      bs = (ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1]).map
        (fun w => if w = 0 then 0 else m + 1 - w) := by
  unfold weightsToBits at h
  by_cases h1 : 255 < ws.length
  · rw [iteT h1] at h; cases h
  rw [iteF h1] at h
  try dsimp only at h
  by_cases h2 : weightTotal ws = 0
  · rw [iteT h2] at h; cases h
  rw [iteF h2] at h
  have hbl : bitLength (weightTotal ws) = Nat.log2 (weightTotal ws) + 1 := by
    unfold bitLength; rw [iteF h2]
  rw [hbl] at h
  by_cases h3 : 2 ^ Nat.log2 (2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws) ≠
      2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws
  · rw [iteT h3] at h; cases h
  rw [iteF h3] at h
  try dsimp only at h
  by_cases h4 : ¬ (1 ∈ ws ++ [Nat.log2 (2 ^ (Nat.log2 (weightTotal ws) + 1) - weightTotal ws) + 1])
  · rw [iteT h4] at h; cases h
  rw [iteF h4] at h
  by_cases h5 : huffmanMaxBits < Nat.log2 (weightTotal ws) + 1
  · rw [iteT h5] at h; cases h
  rw [iteF h5] at h
  cases h
  exact ⟨by omega, h2, rfl, Decidable.of_not_not h3, Decidable.of_not_not h4, by omega, rfl⟩

theorem weightValue_mod_two (w : Nat) : weightValue w % 2 = if w = 1 then 1 else 0 := by
  unfold weightValue
  by_cases h0 : w = 0
  · rw [iteT h0, iteF (by omega)]
  rw [iteF h0]
  by_cases h1 : w = 1
  · rw [iteT h1, h1]
  rw [iteF h1]
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]

theorem weightTotal_mod_two : ∀ (l : List Nat), weightTotal l % 2 = l.count 1 % 2
  | [] => rfl
  | w :: l => by
    rw [weightTotal_cons, List.count_cons, Nat.add_mod, weightValue_mod_two,
      weightTotal_mod_two l]
    by_cases h : w = 1
    · rw [iteT h, show (w == 1) = true from beq_iff_eq.mpr h]
      simp only [iteT (show True from trivial)]
      omega
    · rw [iteF h, show (w == 1) = false from beq_eq_false_iff_ne.mpr h]
      simp only [Bool.false_eq_true, iteF (show ¬False from id)]
      omega

/-- **Completeness.** libzstd accepts every specification-valid weight list, with the same table
log and code lengths: the rank-1 count is even (the total is a power of two at least 2) and
positive (some weight is 1). -/
theorem readStatsWeights_complete (ws : List Nat) (m : Nat) (bs : List Nat)
    (h : weightsToBits ws = some (m, bs)) :
    ∃ all, readStatsWeights ws = .ok (m, ws.length + 1, all) ∧
      bs = all.map (fun w => if w = 0 then 0 else m + 1 - w) := by
  obtain ⟨_, _, _, _, hws, _⟩ := weightsToBits_kraft ws m bs h
  obtain ⟨hlen, h0, hm, hpow, h1, h11, hbs⟩ := weightsToBits_some h
  refine ⟨ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1], ?_, hbs⟩
  have hlt : weightTotal ws < 2 ^ m := by rw [hm]; exact Nat.lt_log2_self
  have hm1 : 1 ≤ m := by omega
  -- the total with the implied weight is 2^m, so the rank-1 count is even
  have htot : weightTotal (ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1]) = 2 ^ m := by
    rw [weightTotal_append]
    show weightTotal ws + (weightValue (Nat.log2 (2 ^ m - weightTotal ws) + 1) + 0) = 2 ^ m
    unfold weightValue
    rw [iteF (by omega), Nat.add_sub_cancel, hpow]
    omega
  have heven : (ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1]).count 1 % 2 = 0 := by
    rw [← weightTotal_mod_two, htot]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.pow_succ, Nat.mul_mod_left]
  have hpos : 0 < (ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1]).count 1 :=
    List.count_pos_iff.mpr h1
  unfold readStatsWeights
  rw [iteF (show ¬ hufHwSize ≤ ws.length by unfold hufHwSize; omega)]
  have hany : ¬ ws.any (fun w => decide (hufTableLogMax < w)) = true := by
    intro ha
    obtain ⟨w, hw, hw12⟩ := List.any_eq_true.mp ha
    have := hws w hw
    have := of_decide_eq_true hw12
    unfold hufTableLogMax at this
    unfold huffmanMaxBits at h11
    omega
  rw [iteF hany]
  try dsimp only
  rw [total_eq, iteF h0, ← hm, iteF (show ¬ hufTableLogMax < m by
    unfold hufTableLogMax; unfold huffmanMaxBits at h11; omega)]
  try dsimp only
  rw [iteF (fun hh => hh hpow)]
  try dsimp only
  rw [iteF (show ¬ ((ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1]).count 1 < 2 ∨
      (ws ++ [Nat.log2 (2 ^ m - weightTotal ws) + 1]).count 1 % 2 = 1) by
    intro hh
    rcases hh with hh | hh
    · omega
    · omega)]

/-- A 13-symbol tree with code lengths 1, 2, …, 11, 12, 12: explicit weights 12, 11, …, 1 and
an implied last weight 1. -/
def twelveBitWeights : List Nat := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

/-- **Divergence (12-bit Huffman codes).** -/
theorem readStatsWeights_accepts_12 :
    readStatsWeights twelveBitWeights = .ok (12, 13, twelveBitWeights ++ [1]) ∧
      weightsToBits twelveBitWeights = none :=
  ⟨rfl, by decide⟩

end Rfc8878Zstd.Relation.LibzstdHuffman
