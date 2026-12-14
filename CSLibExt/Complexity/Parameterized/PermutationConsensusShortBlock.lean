/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClosestString.Reduction
public import CSLibExt.Complexity.Parameterized.PermutationConsensusShortBlock.Internal.Rows
public import CSLibExt.Complexity.Parameterized.PermutationConsensusShortBlock.Internal.Semantics

/-!
# SAT reduces to SHORT-BLOCK-MOVE CLOSEST

Cunha, Sau and Souza show that CLOSEST PERMUTATION is NP-hard for the short block move distance by
reducing from CLOSEST STRING. Their Algorithm 1 sends a bit string of length `n` to the permutation
of `1, …, 2n` that lists the pair `2i-1, 2i` in order or swapped by the bit `i`. The source states
the correctness (Lemmas 10, 11 and 12) with a proof sketch only; the proof is derived here.

The reduction is composed with the reduction of SAT to CLOSEST STRING of
`ClosestString.Reduction`. The two directions of the correctness of Algorithm 1 are in
`Internal.Semantics`: a short block move changes the order of at most one pair, and the pairs of
a bit string that differ from those of another can be swapped one move at a time. The machines
that build the rows in polynomial time are in `Internal.Rows`.

## References

* [L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest permutation
  problems* (§4.2)][cunha2023median]
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ClosestString
open Cslib.Complexity.PermutationConsensus.ShortBlock

open Classical in
/-- Dense CNF-SAT reduces to SHORT-BLOCK-MOVE CLOSEST.

Source: derived here. -/
theorem denseSat_polyManyOneRed_shortBlockClosest :
    PolyManyOneRed Cslib.Complexity.DenseSAT.denseSatDec
      (language (.moves .shortBlock) .closest none) := by
  refine ⟨fun w => bitEncode (rowsOfInst (csInstOf w)),
    (isPolyTime_csInstOf.comp isPolyTime_rowsOfInst).comp rep_bitEncode.isPolyTime, fun w => ?_⟩
  rw [language_encode, csInstOf_eq]
  have hφ : ∀ C ∈ Cslib.Complexity.DenseSAT.decodeCNF w, C.length ≤ w.length := by
    intro C hC
    have := decodeAux_length_le w.length w [] le_rfl C hC
    simpa using this
  have hne : (csInst w.length (Cslib.Complexity.DenseSAT.decodeCNF w)).1 ≠ [] := by
    simp [csInst, csRows]
  change Cslib.Complexity.DenseSAT.denseSatDec w = accepts (.moves .shortBlock) .closest none
    ((csInst w.length (Cslib.Complexity.DenseSAT.decodeCNF w)).1.map (lamFrom 0),
      (csInst w.length (Cslib.Complexity.DenseSAT.decodeCNF w)).2)
  rw [Bool.eq_iff_iff]
  simp only [Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_true_eq]
  rw [accepts_lam _ _ hne (wellFormed_csInst _ _), feasible_csInst_iff _ _ hφ]
  rfl

/-- SHORT-BLOCK-MOVE CLOSEST is NP-hard when the number of rows is part of the input. -/
theorem sat_to_shortBlockClosest :
    PolyManyOneRed Cslib.CookLevin.satDec (language (.moves .shortBlock) .closest none) :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      MetaMathlibExt.cook_levin_SAT_np_complete.1)
    denseSat_polyManyOneRed_shortBlockClosest

end Cslib.Complexity.PermutationConsensus
