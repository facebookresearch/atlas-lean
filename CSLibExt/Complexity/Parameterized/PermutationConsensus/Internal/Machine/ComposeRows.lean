/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.ComposeBits

/-! # The rows of the OR-composition as a polynomial-time map -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability Cslib.Complexity.DenseSAT

/-- The frames of the bits, as a scan. -/
def selFr : List Bool → List Bool := scan (fun (_ : Unit) (b : Bool) => ((), [true, b])) (fun _
    => []) ()

theorem polySelFr : IsPolyTime selFr := polyScan _ _ _

theorem selFr_eq (l : List Bool) : selFr l = framesOf l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [selFr, scan, framesOf, List.flatMap_cons] at ih ⊢; rw [ih]

/-- The padding pairs `01`, one per bit. -/
def pad2 : List Bool → List Bool := scan (fun (_ : Unit) (_ : Bool) => ((), [false, true])) (fun _
    => []) ()

theorem polyPad2 : IsPolyTime pad2 := polyScan _ _ _

theorem pad2_replicate (m : ℕ) (b : Bool) :
    pad2 (List.replicate m b) = (List.replicate m [false, true]).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pad2, scan, List.replicate_succ, List.flatten_cons] at ih ⊢; rw [ih]

/-- The row of a clause, from its payload and the constants. -/
def gC (y : List Bool) : List Bool :=
  frameRow (List.zipWith xor (r0 (r1 (eArg y))) (r0 (eArg y) ++ (eIt y ++ r1 (r1 (eArg y)))))

set_option maxHeartbeats 1000000 in
-- the nested closure terms are slow to unify
theorem polyGC : IsPolyTime gC := by
  unfold gC
  have hT : IsPolyTime fun y => r0 (r1 (eArg y)) := (polyEArg.comp polyR1).comp polyR0
  have hS : IsPolyTime fun y => r0 (eArg y) := polyEArg.comp polyR0
  have hP : IsPolyTime fun y => r1 (r1 (eArg y)) := (polyEArg.comp polyR1).comp polyR1
  have h1 : IsPolyTime fun y => eIt y ++ r1 (r1 (eArg y)) := polyAppend polyEIt hP
  have h2 : IsPolyTime fun y => r0 (eArg y) ++ (eIt y ++ r1 (r1 (eArg y))) := polyAppend hS h1
  have h3 : IsPolyTime fun y => List.zipWith xor (r0 (r1 (eArg y)))
      (r0 (eArg y) ++ (eIt y ++ r1 (r1 (eArg y)))) := polyZipXor hT h2
  exact h3.comp polyFrameRow

/-- The argument of the clause loop of the formula in the item. -/
def innerArg (x : List Bool) : List Bool :=
  delimit (selFr (List.zipWith xor (r0 (eArg x)) (eCb x ++ r0 (eArg x)))) ++ r1 (eArg x)

/-- The rows of the formula in the item. -/
def gA (x : List Bool) : List Bool :=
  idxLoop gC (delimit (toBlocks (unframeBits (eIt x))) ++ innerArg x)

set_option maxHeartbeats 1000000 in
-- the nested closure terms are slow to unify
theorem polyGA : IsPolyTime gA := by
  unfold gA
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hS : IsPolyTime fun y => r0 (eArg y) := polyEArg.comp polyR0
  have hZ : IsPolyTime fun x => List.zipWith xor (r0 (eArg x)) (eCb x ++ r0 (eArg x)) :=
    polyZipXor hS (polyAppend polyECb hS)
  have hI : IsPolyTime innerArg := by
    unfold innerArg
    exact polyAppend ((hZ.comp polySelFr).comp polyDelimit) (polyEArg.comp polyR1)
  have hB : IsPolyTime fun x
      => toBlocks (unframeBits (eIt x)) := (polyEIt.comp hu).comp polyToBlocks
  have h0 : IsPolyTime fun x => delimit (toBlocks (unframeBits (eIt x))) ++ innerArg x :=
    polyAppend (hB.comp polyDelimit) hI
  exact h0.comp (polyIdxLoop polyGC)

/-- The unary length of the selector. -/
def hRefOf (s : List Bool) : List Bool := repBits 1 false (tBin s)

/-- The zero string of the length of a row. -/
def tRefOf (s : List Bool) : List Bool := repBits 2 false (hRefOf s ++ wU s)

/-- The padding pairs, one per slot of the width. -/
def padOf (s : List Bool) : List Bool := pad2 (wU s)

/-- The constants of the clause loop. -/
def kArg (s : List Bool) : List Bool := delimit (hRefOf s) ++ (delimit (tRefOf s) ++ padOf s)

theorem polyKArg : IsPolyTime kArg := by
  have hR : IsPolyTime hRefOf := polyTBin.comp (polyRepBits 1 false)
  have hT : IsPolyTime tRefOf := (polyAppend hR polyWU).comp (polyRepBits 2 false)
  have hP : IsPolyTime padOf := polyWU.comp polyPad2
  unfold kArg
  exact polyAppend (hR.comp polyDelimit) (polyAppend (hT.comp polyDelimit) hP)

/-- The code of the rows of the OR-composition. -/
def rowsCode (s : List Bool) : List Bool :=
  idxLoop gA (delimit (s ++ dummyOf s) ++ kArg s)

theorem polyRowsCode : IsPolyTime rowsCode := by
  unfold rowsCode
  have h0 : IsPolyTime fun s => delimit (s ++ dummyOf s) ++ kArg s :=
    polyAppend ((polyAppend polyIdRaw polyDummyOf).comp polyDelimit) polyKArg
  exact h0.comp (polyIdxLoop polyGA)

theorem gInSem_pk (p : List Bool) (j : ℕ) (arg rest : List Bool) :
    gInSem p j arg rest = pk p (List.replicate j true) (encodeNat j) arg rest := rfl

theorem gC_pk (p cu cb arg rest : List Bool) :
    gC (pk p cu cb arg rest) =
      frameRow (List.zipWith xor (r0 (r1 arg)) (r0 arg ++ (p ++ r1 (r1 arg)))) := by
  simp [gC]

theorem termAtJ_get (g : List Bool → List Bool) (ps : List (List Bool)) (junk arg : List Bool)
    (j : ℕ) (hj : j < ps.length) :
    termAtJ g ps junk arg j = g (gInSem ps[j] j arg (blocksOf (ps.drop (j + 1)) ++ junk)) := by
  have : ps[j]? = some ps[j] := List.getElem?_eq_getElem hj
  simp [termAtJ, this]

/-- The constants of the clause loop. -/
def constArg (h W : ℕ) : List Bool :=
  delimit (List.replicate h false) ++ (delimit (List.replicate (2 * (h + W)) false) ++
    (List.replicate W [false, true]).flatten)

theorem gA_eq (xf : List Bool) (h W k : ℕ) (hk : k < 2 ^ h)
    (hW : ∀ c ∈ decodeCNF xf, c.length ≤ W) (cu rest : List Bool) :
    gA (pk (bitEncode xf) cu (encodeNat k) (constArg h W) rest) =
      bitEncode ((decodeCNF xf).map fun c =>
        (OrCompose.selSlots h k ++ OrCompose.padClause W c).flatMap encodeSlot) := by
  unfold gA
  simp only [eIt_pk, unframeBits_encode, toBlocks_cnf]
  have hI : innerArg (pk (bitEncode xf) cu (encodeNat k) (constArg h W) rest) =
      delimit (framesOf ((List.range h).map (fun j => k.testBit j))) ++
        (delimit (List.replicate (2 * (h + W)) false) ++ (List.replicate W [false,
            true]).flatten) := by
    simp only [innerArg, constArg, eArg_pk, eCb_pk, r0_delimit, r1_delimit, selFr_eq,
      selBits_eq h k hk]
  rw [hI]
  set ps := (decodeCNF xf).map fun c => c.flatMap encodeSlot with hps
  rw [idxLoop_spec_junk gC (partial_frames _) ps, loopSpecJ, hps, List.length_map,
    bitEncode_list_map]
  apply flatMap_range_get
  intro j hj
  have hj' : j < ps.length := by simpa [hps] using hj
  rw [termAtJ_get _ _ _ _ _ hj']
  have hc : (decodeCNF xf)[j].length ≤ W := hW _ (List.getElem_mem hj)
  rw [gInSem_pk, gC_pk]
  simp only [r0_delimit, r1_delimit, hps, List.getElem_map]
  rw [row_eq h W k hk _ hc]
  rfl

end Cslib.Complexity.PermutationConsensus.Machine
