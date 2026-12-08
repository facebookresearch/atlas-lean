/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.Huffman

/-!
# Properties of the Huffman tree-description specification

`weightsToBits_kraft`: every accepted description yields Kraft-complete code lengths: the
Kraft sum of the code lengths at depth `Max_Number_of_Bits` is exactly `2^Max_Number_of_Bits`,
every length is at most `Max_Number_of_Bits ≤ 11`, and some symbol has the maximum length.
Assigning the codewords (prefix-freeness) is not formalized.
-/

namespace Rfc8878Zstd.Spec

theorem weightTotal_cons (w : Nat) (ws : List Nat) :
    weightTotal (w :: ws) = weightValue w + weightTotal ws := rfl

theorem weightTotal_append (a b : List Nat) :
    weightTotal (a ++ b) = weightTotal a + weightTotal b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    show weightTotal (x :: (xs ++ b)) = weightTotal (x :: xs) + weightTotal b
    rw [weightTotal_cons, weightTotal_cons, ih, Nat.add_assoc]

theorem weightValue_le_total : ∀ (ws : List Nat) (w : Nat), w ∈ ws → weightValue w ≤ weightTotal ws
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, w, h => by
    rw [weightTotal_cons]
    rcases List.mem_cons.mp h with hx | hx
    · rw [hx]; exact Nat.le_add_right _ _
    · have := weightValue_le_total xs w hx; omega

/-- The code length a weight gets at depth `m`. -/
def bitsOf (m w : Nat) : Nat := if w = 0 then 0 else m + 1 - w

theorem kraft_cons (m b : Nat) (bs : List Nat) :
    kraft m (b :: bs) = (if b = 0 then 0 else 2 ^ (m - b)) + kraft m bs := rfl

theorem kraft_map (m : Nat) : ∀ (l : List Nat), (∀ w ∈ l, w ≤ m) →
    kraft m (l.map (bitsOf m)) = weightTotal l
  | [], _ => rfl
  | w :: ws, h => by
    rw [List.map_cons, kraft_cons, weightTotal_cons,
      kraft_map m ws (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hw := h w List.mem_cons_self
    congr 1
    unfold bitsOf weightValue
    by_cases h0 : w = 0
    · rw [iteT h0, iteT h0, iteT rfl]
    · rw [iteF h0, iteF h0, iteF (show ¬ m + 1 - w = 0 by omega)]
      congr 1
      omega

theorem log2_lt_of_lt (n m : Nat) (hn : n ≠ 0) (h : n < 2 ^ m) : Nat.log2 n < m :=
  (Nat.log2_lt hn).mpr h

/-- **Completeness.** An accepted description gives Kraft-complete code lengths of depth
`Max_Number_of_Bits ≤ 11`. -/
theorem weightsToBits_kraft (ws : List Nat) (m : Nat) (bs : List Nat)
    (h : weightsToBits ws = some (m, bs)) :
    kraft m bs = 2 ^ m ∧ m ≤ huffmanMaxBits ∧ (∀ b ∈ bs, b ≤ m) ∧ m ∈ bs ∧
      (∀ w ∈ ws, w ≤ m) ∧ 1 ≤ m := by
  unfold weightsToBits at h
  by_cases h1 : 255 < ws.length
  · rw [iteT h1] at h; cases h
  rw [iteF h1] at h
  try dsimp only at h
  by_cases h2 : weightTotal ws = 0
  · rw [iteT h2] at h; cases h
  rw [iteF h2] at h
  generalize ht : weightTotal ws = total at h h2
  have hm : bitLength total = Nat.log2 total + 1 := by unfold bitLength; rw [iteF h2]
  have hlt : total < 2 ^ bitLength total := by rw [hm]; exact Nat.lt_log2_self
  have hle : 2 ^ (bitLength total - 1) ≤ total := by
    rw [hm, Nat.add_sub_cancel]; exact Nat.log2_self_le h2
  generalize hmm : bitLength total = mb at h hlt hle
  by_cases h3 : 2 ^ Nat.log2 (2 ^ mb - total) ≠ 2 ^ mb - total
  · rw [iteT h3] at h; cases h
  rw [iteF h3] at h
  have hpow : 2 ^ Nat.log2 (2 ^ mb - total) = 2 ^ mb - total := Decidable.of_not_not h3
  clear h3
  try dsimp only at h
  generalize hlw : Nat.log2 (2 ^ mb - total) + 1 = lw at h
  by_cases h4 : ¬ (1 ∈ ws ++ [lw])
  · rw [iteT h4] at h; cases h
  rw [iteF h4] at h
  have h1m : 1 ∈ ws ++ [lw] := Decidable.of_not_not h4
  clear h4
  by_cases h5 : huffmanMaxBits < mb
  · rw [iteT h5] at h; cases h
  rw [iteF h5] at h
  cases h
  -- the last weight's value completes the total
  have hlv : weightValue lw = 2 ^ m - total := by
    unfold weightValue
    rw [iteF (show ¬ lw = 0 by omega), ← hlw, Nat.add_sub_cancel, hpow]
  have htot : weightTotal (ws ++ [lw]) = 2 ^ m := by
    rw [weightTotal_append, ht]
    show total + (weightValue lw + 0) = _
    rw [hlv]; omega
  have hpos : 0 < 2 ^ m - total := by omega
  have hall : ∀ w ∈ ws ++ [lw], w ≤ m := by
    intro w hw
    by_cases hw0 : w = 0
    · omega
    have hv : 2 ^ (w - 1) < 2 ^ m := by
      rcases List.mem_append.mp hw with hw' | hw'
      · have := weightValue_le_total ws w hw'
        unfold weightValue at this
        rw [iteF hw0, ht] at this
        omega
      · rw [List.mem_singleton.mp hw'] at hw0 ⊢
        have : weightValue lw = 2 ^ (lw - 1) := by unfold weightValue; rw [iteF hw0]
        rw [← this, hlv]; omega
    have hlt' : w - 1 < m := by
      apply Nat.lt_of_not_le
      intro hle'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle'
      omega
    omega
  refine ⟨?_, Nat.le_of_not_lt h5, ?_, ?_, fun w hw => hall w (List.mem_append_left _ hw),
    hall 1 h1m⟩
  · have := kraft_map m (ws ++ [lw]) hall
    unfold bitsOf at this
    rw [this, htot]
  · intro b hb
    obtain ⟨w, hw, hbw⟩ := List.mem_map.mp hb
    rw [← hbw]
    by_cases hw0 : w = 0
    · rw [iteT hw0]; exact Nat.zero_le _
    · rw [iteF hw0]; have := hall w hw; omega
  · refine List.mem_map.mpr ⟨1, h1m, ?_⟩
    rw [iteF (show ¬ (1 : Nat) = 0 by decide)]
    omega

end Rfc8878Zstd.Spec
