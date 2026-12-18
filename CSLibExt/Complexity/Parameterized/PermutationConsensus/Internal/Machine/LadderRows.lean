/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.BridgeRows
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.BreakpointLadder

/-! # The ladder rows as a polynomial-time map -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

/-- The ladder rows of binary rows. -/
def ladderRowsFn (rows : List (List Bool)) : List (List ℕ) := rows.map Ladder.ladderWord

theorem side_cons (b : Bool) (r : List Bool) (i : ℕ) :
    Ladder.side (b :: r) (i + 1) = xor b (Ladder.side r i) := by
  have : ∀ (l : List Bool) (c : Bool), l.foldl xor c = xor c (l.foldl xor false) := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons x l ih =>
      intro c
      rw [List.foldl_cons, List.foldl_cons, ih (xor c x), ih (xor false x)]
      cases c <;> cases x <;> cases (l.foldl xor false) <;> rfl
  simp only [Ladder.side, List.take_succ_cons, List.foldl_cons]
  rw [this]
  simp

/-- The side blocks of a row: the framed sides after `0, 1, …, |r|` bits. -/
def sideScan : List Bool → List Bool :=
  scan (fun (q : Bool) (b : Bool) => (xor q b, delimit [q])) (fun q => delimit [q]) false

theorem polySideScan : IsPolyTime sideScan := polyScan _ _ _

theorem sideScan_gen (r : List Bool) : ∀ q : Bool,
    scan (fun (q : Bool) (b : Bool) => (xor q b, delimit [q])) (fun q => delimit [q]) q r =
      bitEncode ((List.range (r.length + 1)).map fun i => xor q (Ladder.side r i)) := by
  induction r with
  | nil => intro q; simp [scan, bitEncode_list_eq, Ladder.side_zero]; rfl
  | cons b r ih =>
    intro q
    rw [scan, ih (xor q b)]
    have e : List.range (r.length + 1 + 1) = 0 :: (List.range (r.length + 1)).map Nat.succ :=
      List.range_succ_eq_map
    simp only [List.length_cons]
    rw [e, List.map_cons, List.map_map, bitEncode_list_eq (_ :: _), List.flatMap_cons,
      ← bitEncode_list_eq]
    have h2 : ((List.range (r.length + 1)).map fun i => xor (xor q b) (Ladder.side r i)) =
        List.map ((fun i => xor q (Ladder.side (b :: r) i))
            ∘ Nat.succ) (List.range (r.length + 1)) := by
      apply List.map_congr_left
      intro i _
      simp [side_cons]
    rw [h2]
    simp [Ladder.side_zero, bitEncode_bool]

theorem sideScan_eq (r : List Bool) :
    sideScan r = bitEncode ((List.range (r.length + 1)).map (Ladder.side r)) := by
  have := sideScan_gen r false
  unfold sideScan
  simpa using this

/-- The strand bit of a ladder layer: the side, flipped on the second strand. -/
def cFn (f : Bool) (x : List Bool) : List Bool := if f then negBits (eIt x) else eIt x

theorem polyCFn (f : Bool) : IsPolyTime (cFn f) := by
  cases f
  · exact polyEIt
  · exact polyEIt.comp polyNegBits

/-- The letter of a ladder layer for the strand bit in the item. -/
def gLad (f : Bool) (x : List Bool) : List Bool :=
  condCopy (cFn f x ++ delimit (false :: binSucc (eCb x))) ++
  condCopy (negBits (cFn f x) ++ delimit (true :: eCb x))

theorem polyGLad (f : Bool) : IsPolyTime (gLad f) := by
  unfold gLad
  have hF1 : IsPolyTime fun x => delimit (true :: eCb x) :=
    (polyAppend (polyConst [true]) polyECb).comp polyDelimit
  have hF2 : IsPolyTime fun x => delimit (false :: binSucc (eCb x)) :=
    (polyAppend (polyConst [false]) (polyECb.comp polyBinSucc)).comp polyDelimit
  exact polyAppend ((polyAppend (polyCFn f) hF2).comp polyCondCopy)
    ((polyAppend ((polyCFn f).comp polyNegBits) hF1).comp polyCondCopy)

theorem gLad_pk (f s : Bool) (cu : List Bool) (j : ℕ) (arg rest : List Bool) :
    gLad f (pk [s] cu (encodeNat j) arg rest) = bitEncode [Ladder.node j (xor f s)] := by
  have h1 : encodeNat (2 * j + 1) = true :: encodeNat j := encodeNat_odd j
  have h2 : encodeNat (2 * j + 2) = false :: binSucc (encodeNat j) := by
    rw [binSucc_encodeNat, show 2 * j + 2 = 2 * (j + 1) by omega,
      encodeNat_even (j + 1) (by omega)]
  cases f <;> cases s <;>
    simp [gLad, cFn, negBits_single, condCopy_true, condCopy_false, bitEncode_list_eq,
      Ladder.node, h1, h2]

/-- The code of one strand of a ladder row. -/
def ladderStrand (f : Bool) (r : List Bool) : List Bool :=
  idxLoop (gLad f) (delimit (sideScan r) ++ [])

theorem polyLadderStrand (f : Bool) : IsPolyTime (ladderStrand f) := by
  unfold ladderStrand
  exact ((polySideScan.comp polyDelimit).comp (polyAppend polyIdRaw (polyConst []))).comp
    (polyIdxLoop (polyGLad f))

theorem ladderStrand_eq (f : Bool) (r : List Bool) :
    ladderStrand f r = bitEncode (Ladder.chain r f) := by
  unfold ladderStrand
  set l : List Bool := (List.range (r.length + 1)).map (Ladder.side r) with hl
  have hlen : l.length = r.length + 1 := by simp [hl]
  rw [sideScan_eq, ← hl, bitEncode_eq_blocksOf, idxLoop_spec, loopSpec, List.length_map, hlen,
    Ladder.chain, bitEncode_list_map]
  apply List.flatMap_congr
  intro j hj
  have hj' : j < l.length := by rw [hlen]; exact List.mem_range.mp hj
  rw [termAt_blocks _ _ _ _ hj']
  have hlj : l[j] = Ladder.side r j := by simp [hl]
  rw [hlj, bitEncode_bool, gLad_pk]
  simp [bitEncode_list_eq]

/-- The code of the word of a ladder row. -/
def gLadOut (x : List Bool) : List Bool :=
  delimit (ladderStrand false (unframeBits (eIt x)) ++ ladderStrand true (unframeBits (eIt x)))

set_option maxHeartbeats 1000000 in
-- the nested closure terms are slow to unify
theorem polyGLadOut : IsPolyTime gLadOut := by
  unfold gLadOut
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h0 : IsPolyTime fun x => ladderStrand false (unframeBits (eIt x)) :=
    (polyEIt.comp hu).comp (polyLadderStrand false)
  have h1 : IsPolyTime fun x => ladderStrand true (unframeBits (eIt x)) :=
    (polyEIt.comp hu).comp (polyLadderStrand true)
  have h2 : IsPolyTime fun x => ladderStrand false (unframeBits (eIt x)) ++
      ladderStrand true (unframeBits (eIt x)) := polyAppend h0 h1
  exact h2.comp polyDelimit

def ladderCode (s : List Bool) : List Bool := idxLoop gLadOut (delimit s ++ [])

theorem polyLadderCode : IsPolyTime ladderCode := by
  unfold ladderCode
  exact (polyAppend polyDelimit (polyConst [])).comp (polyIdxLoop polyGLadOut)

theorem ladderCode_eq (rows : List (List Bool)) :
    ladderCode (bitEncode rows) = bitEncode (ladderRowsFn rows) := by
  unfold ladderCode ladderRowsFn
  rw [bitEncode_eq_blocksOf, idxLoop_spec, loopSpec, List.length_map, bitEncode_list_map]
  apply flatMap_range_get
  intro j hj
  rw [termAt_blocks _ _ _ _ hj]
  simp only [gLadOut, eIt_pk, unframeBits_encode, ladderStrand_eq, Ladder.ladderWord,
    bitEncode_list_append]

/-- **The ladder rows are computable in polynomial time.** -/
theorem isPolyTime_ladderRowsFn : IsPolyTime ladderRowsFn :=
  polyEncoded polyLadderCode ladderCode_eq

end Cslib.Complexity.PermutationConsensus.Machine
