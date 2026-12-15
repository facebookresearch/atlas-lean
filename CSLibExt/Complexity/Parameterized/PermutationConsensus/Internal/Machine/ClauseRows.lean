/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.CubeRows

/-! # The clause rows as a polynomial-time map -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

/-- The scan computing the blocks of a dense clause. -/
def slotStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some a, b => (none, slotBlock a b)

def slotScan : List Bool → List Bool := scan slotStep (fun _ => []) none

theorem polySlotScan : IsPolyTime slotScan := polyScan _ _ _

theorem slotScan_eq (cl : List Bool) : slotScan cl = slotBlocks cl := by
  have h : ∀ cl : List Bool, scan slotStep (fun _ => []) none cl = slotBlocks cl := by
    intro cl
    induction cl using slotBlocks.induct with
    | case1 a b rest ih => simp [scan, slotStep, slotBlocks, ih]
    | case2 l h =>
      rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
      · rfl
      · simp [scan, slotStep, slotBlocks]
      · exact absurd rfl (h a b r)
  exact h cl

/-- The code of one clause row. -/
def gClause (x : List Bool) : List Bool :=
  frameRow (slotScan (unframeBits (eIt x)) ++ [true, false, true, false])

theorem polyGClause : IsPolyTime gClause := by
  unfold gClause
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  exact ((polyEIt.comp hu).comp (polyAppend polySlotScan (polyConst _))).comp polyFrameRow

def clauseCode (s : List Bool) : List Bool := idxLoop gClause (delimit s ++ [])

theorem polyClauseCode : IsPolyTime clauseCode := by
  unfold clauseCode
  exact (polyAppend polyDelimit (polyConst [])).comp (polyIdxLoop polyGClause)

theorem clauseCode_eq (φ : List (List Bool)) :
    clauseCode (bitEncode φ) = bitEncode (clauseRowsFn φ) := by
  unfold clauseCode clauseRowsFn
  rw [bitEncode_eq_blocksOf, idxLoop_spec, loopSpec, List.length_map, bitEncode_list_map]
  apply flatMap_range_get
  intro j hj
  rw [termAt_blocks _ _ _ _ hj]
  simp only [gClause, eIt_pk, unframeBits_encode, slotScan_eq, clauseRowBits, frameRow]

/-- **The clause rows are computable in polynomial time.** -/
theorem isPolyTime_clauseRowsFn : IsPolyTime clauseRowsFn :=
  polyEncoded polyClauseCode clauseCode_eq

end Cslib.Complexity.PermutationConsensus.Machine
