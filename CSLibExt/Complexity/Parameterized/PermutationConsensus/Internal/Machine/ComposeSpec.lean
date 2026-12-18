/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.ComposeRows

/-! # The code of the OR-composition rows is the code of the composed dense rows -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability Cslib.Complexity.DenseSAT

/-- The dense bits of the clauses of the OR-composition. -/
def composeRows (xs : List (List Bool)) : List (List Bool) :=
  (OrCompose.compose xs).2.map fun c => c.flatMap encodeSlot

theorem zipIdx_flatMap_range {α β : Type} (f : α → ℕ → List β) (l : List α) :
    ∀ n, (l.zipIdx n).flatMap (fun p => f p.1 p.2) =
      (List.range l.length).flatMap (fun k => (l[k]?).elim [] (fun a => f a (n + k))) := by
  induction l with
  | nil => intro n; rfl
  | cons a l ih =>
    intro n
    rw [List.zipIdx_cons, List.flatMap_cons, ih (n + 1), List.length_cons,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro k _
    rw [show n + (k + 1) = n + 1 + k by omega]

theorem blocksOf_replicate (d : ℕ) (q : List Bool) :
    blocksOf (List.replicate d q) = (List.replicate d (delimit q)).flatten := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, ih]

theorem blocksOf_append (a b : List (List Bool)) : blocksOf (a ++ b) = blocksOf a
    ++ blocksOf b := by
  simp [blocksOf, List.flatten_append]

theorem decodeCNF_pad : decodeCNF [false, false] = [[]] := by
  simp [decodeCNF, decodeAux]

theorem kArg_eq (xs : List (List Bool)) :
    kArg (bitEncode xs) = constArg (Nat.size xs.length) (OrCompose.widthOf xs) := by
  have hR : hRefOf (bitEncode xs) = List.replicate (Nat.size xs.length) false := by
    unfold hRefOf
    rw [tBin_eq, repBits_eq]
    simp
  have hW := wU_eq xs
  have hT : tRefOf (bitEncode xs) =
      List.replicate (2 * (Nat.size xs.length + OrCompose.widthOf xs)) false := by
    unfold tRefOf
    rw [hR, hW, repBits_eq]
    simp
  have hP : padOf (bitEncode xs) = (List.replicate (OrCompose.widthOf xs) [false,
      true]).flatten := by
    unfold padOf
    rw [hW, pad2_replicate]
  unfold kArg constArg
  rw [hR, hT, hP]

theorem rowsCode_eq (xs : List (List Bool)) :
    rowsCode (bitEncode xs) = bitEncode (composeRows xs) := by
  set t := xs.length with ht
  set h := Nat.size t with hh
  set W := OrCompose.widthOf xs with hW
  set d := 2 ^ h - t with hd
  set P : List (List Bool) := xs ++ List.replicate d [false, false] with hP
  have htlt : t < 2 ^ h := Nat.lt_size_self t
  have hPlen : P.length = 2 ^ h := by simp [hP]; omega
  have hitems : bitEncode xs ++ dummyOf (bitEncode xs) = blocksOf (P.map bitEncode) := by
    rw [dummyOf_eq, bitEncode_eq_blocksOf xs, hP, List.map_append, blocksOf_append,
        List.map_replicate,
      blocksOf_replicate]
    rfl
  unfold rowsCode
  rw [hitems, kArg_eq, idxLoop_spec, loopSpec, List.length_map]
  have hpad : OrCompose.padFormulas h (xs.map decodeCNF) = P.map decodeCNF := by
    simp [OrCompose.padFormulas, hP, decodeCNF_pad, hd, ht]
  have hrhs : composeRows xs = (List.range P.length).flatMap (fun k =>
      ((P.map decodeCNF)[k]?).elim [] (fun φ =>
        (φ.map fun c => OrCompose.selSlots h k ++ OrCompose.padClause W c).map
          fun c => c.flatMap encodeSlot)) := by
    unfold composeRows OrCompose.compose OrCompose.taggedClauses
    simp only []
    rw [hpad, List.map_flatMap]
    have hz := zipIdx_flatMap_range (fun (φ : CNF) (k : ℕ) =>
      (φ.map fun c => OrCompose.selSlots h k ++ OrCompose.padClause W c).map
        fun c => c.flatMap encodeSlot) (P.map decodeCNF) 0
    simp only [Nat.zero_add, List.length_map] at hz
    rw [← ht, ← hh, ← hW]
    exact hz
  rw [hrhs, bitEncode_list_flatMap]
  apply List.flatMap_congr
  intro k hk
  have hk' : k < P.length := List.mem_range.mp hk
  rw [termAt_blocks _ P _ _ hk']
  have hk2 : k < 2 ^ h := by omega
  have hmem : ∀ c ∈ decodeCNF P[k], c.length ≤ W := by
    intro c hc
    have hPk : P[k] ∈ P := List.getElem_mem hk'
    rcases List.mem_append.mp hPk with hx | hx
    · exact le_trans (OrCompose.length_decodeCNF_le _ c hc) (ClosestSearch.length_le_widthOf hx)
    · obtain ⟨_, hq⟩ := List.mem_replicate.mp hx
      rw [hq, decodeCNF_pad] at hc
      simp at hc
      simp [hc]
  rw [gA_eq _ h W k hk2 hmem]
  have : (P.map decodeCNF)[k]? = some (decodeCNF P[k]) := by simp [hk']
  simp only [this, List.map_map]
  rfl

end Cslib.Complexity.PermutationConsensus.Machine
