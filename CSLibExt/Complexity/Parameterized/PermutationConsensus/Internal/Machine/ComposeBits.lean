/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.Compose

/-! # Bit-level facts for the OR-composition rows -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability Cslib.Complexity.DenseSAT

theorem encodeNat_getD (k j : ℕ) : (encodeNat k).getD j false = k.testBit j := by
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [encodeNat_zero]
      · rw [encodeNat_even m hm]
        cases j with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, show 2 * m / 2 = m by omega]
          simpa using ih m (by omega) j
    · rw [encodeNat_odd m]
      cases j with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega]
        simpa using ih m (by omega) j

theorem selBits_eq (h k : ℕ) (_hk : k < 2 ^ h) :
    List.zipWith xor (List.replicate h false) (encodeNat k ++ List.replicate h false) =
      (List.range h).map (fun j => k.testBit j) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < h := by simpa using h2
    simp only [List.getElem_zipWith, List.getElem_replicate, List.getElem_map, List.getElem_range]
    have hg : (encodeNat k ++ List.replicate h false)[j]'(by
        simp only [List.length_zipWith, List.length_replicate, List.length_append] at h1 ⊢; omega) =
        k.testBit j := by
      rw [← encodeNat_getD]
      by_cases hl : j < (encodeNat k).length
      · simp [List.getElem_append_left hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      · have : (encodeNat k).getD j false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [this, List.getElem_append_right (by omega)]
        simp
    rw [hg]
    simp

theorem selSlots_flatMap (h k : ℕ) :
    (OrCompose.selSlots h k).flatMap encodeSlot =
      framesOf ((List.range h).map (fun j => k.testBit j)) := by
  unfold OrCompose.selSlots framesOf
  rw [List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp [encodeSlot]

theorem zip_zeros (m : ℕ) (s : List Bool) :
    List.zipWith xor (List.replicate m false) s = s.take m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih => cases s <;> simp [List.replicate_succ, ih]

theorem length_flatMap_encodeSlot (c : Clause) :
    (c.flatMap encodeSlot).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons s c ih => cases s <;> simp [encodeSlot, ih] <;> omega

theorem length_framesOf (bits : List Bool) : (framesOf bits).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [framesOf] at ih ⊢; omega

theorem take_flatten_replicate (W m : ℕ) (hm : m ≤ W) :
    ((List.replicate W [false, true]).flatten).take (2 * m) =
      (List.replicate m [false, true]).flatten := by
  induction W generalizing m with
  | zero => simp at hm; simp [hm]
  | succ W ih =>
    cases m with
    | zero => simp
    | succ m =>
      have := ih m (by omega)
      have e : 2 * (m + 1) = 2 + 2 * m := by omega
      rw [e, List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons,
        List.take_append, List.take_of_length_le (by simp)]
      simp only [List.length_cons, List.length_nil]
      simpa using this

theorem row_eq (h W k : ℕ) (_hk : k < 2 ^ h) (c : Clause) (hc : c.length ≤ W) :
    List.zipWith xor (List.replicate (2 * (h + W)) false)
      (framesOf ((List.range h).map (fun j => k.testBit j)) ++
        (c.flatMap encodeSlot ++ (List.replicate W [false, true]).flatten)) =
      (OrCompose.selSlots h k ++ OrCompose.padClause W c).flatMap encodeSlot := by
  rw [zip_zeros, List.flatMap_append, selSlots_flatMap]
  unfold OrCompose.padClause
  rw [List.flatMap_append]
  have hA : (framesOf ((List.range h).map (fun j => k.testBit j))).length = 2 * h := by
    rw [length_framesOf]; simp
  have hB := length_flatMap_encodeSlot c
  have hrep : ((List.replicate (W - c.length) (none : Option Bool)).flatMap encodeSlot) =
      (List.replicate (W - c.length) [false, true]).flatten := by
    induction (W - c.length) with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, encodeSlot, ih]
  rw [hrep]
  have h2 : 2 * (h + W) = 2 * h + 2 * c.length + 2 * (W - c.length) := by omega
  rw [h2, ← List.append_assoc, List.take_append]
  have e1 : (framesOf ((List.range h).map (fun j => k.testBit j)) ++ c.flatMap encodeSlot).take
      (2 * h + 2 * c.length + 2 * (W - c.length)) =
      framesOf ((List.range h).map (fun j => k.testBit j)) ++ c.flatMap encodeSlot :=
    List.take_of_length_le (by simp [hA, hB])
  have e2 : 2 * h + 2 * c.length + 2 * (W - c.length) -
      (framesOf ((List.range h).map (fun j => k.testBit j)) ++ c.flatMap encodeSlot).length =
      2 * (W - c.length) := by simp [hA, hB]
  rw [e1, e2, take_flatten_replicate W (W - c.length) (by omega)]
  simp [List.append_assoc]

end Cslib.Complexity.PermutationConsensus.Machine
