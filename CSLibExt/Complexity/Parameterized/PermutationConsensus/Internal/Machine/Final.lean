/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.ComposeSpec
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.FifthMetricCnf

/-! # The closest permutation instances of the OR-composition are polynomial-time -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability Cslib.Complexity.DenseSAT
open HammingCnf ClosestSearch

theorem compose_clause_length_eq (xs : List (List Bool)) :
    ∀ c ∈ (OrCompose.compose xs).2, c.length = (OrCompose.compose xs).1 := by
  intro c hc
  have h1 := ClosestSearch.compose_clause_length xs c hc
  have hsat : OrCompose.compose xs = (Nat.size xs.length + OrCompose.widthOf xs,
      OrCompose.taggedClauses (Nat.size xs.length) (OrCompose.widthOf xs)
        (OrCompose.padFormulas (Nat.size xs.length) (xs.map decodeCNF))) := rfl
  rw [hsat] at hc h1 ⊢
  obtain ⟨k, φ, c0, _, _, rfl⟩ := (OrCompose.mem_taggedClauses _ _ _ _).mp hc
  simp only [List.length_append, OrCompose.length_selSlots, OrCompose.padClause,
    List.length_replicate] at h1 ⊢
  omega

theorem ofFn_toSlots (n : ℕ) (c : Clause) (hc : c.length = n) :
    List.ofFn (OrCompose.toSlots n c) = c := by
  subst hc
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [OrCompose.toSlots, List.getElem?_eq_getElem h2]

theorem denseBits_toSlots (n : ℕ) (c : Clause) (hc : c.length = n) :
    denseBits (OrCompose.toSlots n c) = c.flatMap encodeSlot := by
  unfold denseBits
  rw [ofFn_toSlots n c hc]

theorem denseBits_compose (xs : List (List Bool)) :
    ((OrCompose.compose xs).2.map (OrCompose.toSlots (OrCompose.compose xs).1)).map denseBits =
      composeRows xs := by
  rw [List.map_map, composeRows]
  apply List.map_congr_left
  intro c hc
  exact denseBits_toSlots _ _ (compose_clause_length_eq xs c hc)

theorem closestInstMoves_eq (xs : List (List Bool)) :
    closestInstMoves xs =
      (cubeRowsFn (forcingRowsFn (List.replicate (OrCompose.compose xs).1 true) ++
        clauseRowsFn (composeRows xs)), 2 * (OrCompose.compose xs).1 + 2) := by
  unfold closestInstMoves
  rw [permRows_eq, clauseRowsFn, denseBits_compose]
  rfl

theorem ladderRows_eq (n : ℕ) (φ : List (Cl n)) :
    ladderRows n φ = ladderRowsFn (forcingRowsFn (List.replicate n true) ++
      clauseRowsFn (φ.map denseBits)) := by
  unfold ladderRows ladderRowsFn
  have h1 : (hamRows n φ).map (fun v => Ladder.ladderWord (List.ofFn (toCube v))) =
      ((hamRows n φ).map rowBits).map Ladder.ladderWord := by
    simp only [List.map_map]; rfl
  rw [h1]
  congr 1
  simp only [hamRows, List.map_append, List.map_map]
  rw [forcingRowsFn_eq n (List.replicate n true) (by simp), clauseRowsFn, List.map_map]
  congr 1
  apply List.map_congr_left
  intro cl _
  exact (clauseRowBits_dense cl).symm

theorem closestInstBreakpoint_eq (xs : List (List Bool)) :
    closestInstBreakpoint xs =
      (ladderRowsFn (forcingRowsFn (List.replicate (OrCompose.compose xs).1 true) ++
        clauseRowsFn (composeRows xs)), 2 * (2 * (OrCompose.compose xs).1 + 2)) := by
  unfold closestInstBreakpoint
  rw [ladderRows_eq, clauseRowsFn, denseBits_compose]
  rfl

theorem lastLoop_eq {α : Type} [BitstringEncoding α] (f : List Bool → List Bool) (l : List α)
    (hl : l ≠ []) :
    loopOn (fun x => condCopy (negBits (ne (eAcc x)) ++ f (eCb x))) (bitEncode l) =
      f (encodeNat (l.length - 1)) := by
  rw [bitEncode_eq_blocksOf, loopOn_blocks, loopSpec, List.length_map]
  have hterm : ∀ j ∈ List.range l.length,
      termAt (fun x => condCopy (negBits (ne (eAcc x)) ++ f (eCb x))) (l.map bitEncode) [] j =
        if j + 1 = l.length then f (encodeNat (l.length - 1)) else [] := by
    intro j hj
    have hj' : j < l.length := List.mem_range.mp hj
    rw [termAt_blocks _ l _ _ hj']
    simp only [eAcc_pk, eCb_pk]
    by_cases hlast : j + 1 = l.length
    · have : (l.map bitEncode).drop (j + 1) = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [this, blocksOf_nil, ne_nil, negBits_single]
      have hj2 : l.length - 1 = j := by omega
      simp [condCopy_true, hlast, hj2]
    · obtain ⟨p, rest, hd⟩ : ∃ p rest, (l.map bitEncode).drop (j + 1) = p :: rest := by
        have hlt : j + 1 < (l.map bitEncode).length := by simp; omega
        exact ⟨(l.map bitEncode)[j + 1], (l.map bitEncode).drop (j + 2),
          List.drop_eq_getElem_cons hlt⟩
      rw [hd, ne_blocksOf_cons, negBits_single]
      simp [condCopy_false, hlast]
  rw [List.flatMap_congr hterm]
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by
    have : l.length ≠ 0 := fun h => hl (List.length_eq_zero_iff.mp h)
    omega⟩
  rw [hm, List.range_succ, List.flatMap_append]
  have h1 : (List.range m).flatMap (fun j => if j + 1
      = m + 1 then f (encodeNat (m + 1 - 1)) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    have := List.mem_range.mp hj
    have hne : ¬ (j + 1 = m + 1) := by omega
    simp only [hne, ite_false]
  rw [h1]
  simp

/-- The step producing a binary radius from the last item. -/
def gRad (pre : List Bool) (x : List Bool) : List Bool :=
  condCopy (negBits (ne (eAcc x)) ++ (pre ++ binSucc (eCb x)))

theorem polyGRad (pre : List Bool) : IsPolyTime (gRad pre) := by
  unfold gRad
  have h1 : IsPolyTime fun x => pre ++ binSucc (eCb x) :=
    polyAppend (polyConst pre) (polyECb.comp polyBinSucc)
  have h2 : IsPolyTime fun x => negBits (ne (eAcc x)) ++ (pre ++ binSucc (eCb x)) :=
    polyAppend (polyEAcc.comp (polyNe.comp polyNegBits)) h1
  exact h2.comp polyCondCopy

theorem radCode_eq (pre : List Bool) (n : ℕ) :
    loopOn (gRad pre) (bitEncode (List.replicate n true ++ [true])) = pre ++ encodeNat (n + 1) := by
  have := lastLoop_eq (fun cb => pre ++ binSucc cb) (List.replicate n true ++ [true]) (by simp)
  have e : gRad pre = fun x => condCopy (negBits (ne (eAcc x)) ++ (pre ++ binSucc (eCb x))) :=
    funext fun _ => rfl
  rw [e]
  simpa [binSucc_encodeNat] using this

/-- The unary number of slots of the OR-composition. -/
def uOf (s : List Bool) : List Bool := onesOf (hRefOf s ++ wU s)

theorem polyUOf : IsPolyTime uOf := by
  have hR : IsPolyTime hRefOf := polyTBin.comp (polyRepBits 1 false)
  exact (polyAppend hR polyWU).comp polyOnesOf

theorem uOf_eq (xs : List (List Bool)) :
    uOf (bitEncode xs) = List.replicate (OrCompose.compose xs).1 true := by
  have hR : hRefOf (bitEncode xs) = List.replicate (Nat.size xs.length) false := by
    unfold hRefOf
    rw [tBin_eq, repBits_eq]
    simp
  unfold uOf
  rw [hR, wU_eq, onesOf_eq]
  simp [OrCompose.compose]

/-- The code of the rows of the closest instance, shared by both families. -/
def rowsOf (s : List Bool) : List Bool := forcingCode (uOf s) ++ clauseCode (rowsCode s)

theorem polyRowsOf : IsPolyTime rowsOf := by
  unfold rowsOf
  exact polyAppend (polyUOf.comp polyForcingCode) (polyRowsCode.comp polyClauseCode)

theorem rowsOf_eq (xs : List (List Bool)) :
    rowsOf (bitEncode xs)
        = bitEncode (forcingRowsFn (List.replicate (OrCompose.compose xs).1 true) ++
      clauseRowsFn (composeRows xs)) := by
  unfold rowsOf
  rw [uOf_eq, rowsCode_eq, forcingCode_eq, clauseCode_eq, bitEncode_list_append]

/-- The code of the closest instance for the four move metrics. -/
def movesCode (s : List Bool) : List Bool :=
  delimit (cubeCode (rowsOf s)) ++ loopOn (gRad [false]) (bitEncode (uOf s ++ [true]))

/-- The code of the closest instance for the breakpoint distance. -/
def bpCode (s : List Bool) : List Bool :=
  delimit (ladderCode (rowsOf s)) ++ loopOn (gRad [false, false]) (bitEncode (uOf s ++ [true]))

theorem polyRad (pre : List Bool) :
    IsPolyTime fun s => loopOn (gRad pre) (bitEncode (uOf s ++ [true])) :=
  ((polyAppend polyUOf (polyConst [true])).comp
    (VerifierPoly.isPolyTime_bitEncode (α := List Bool))).comp (polyLoopOn (polyGRad pre))

theorem polyMovesCode : IsPolyTime movesCode := by
  unfold movesCode
  exact polyAppend ((polyRowsOf.comp polyCubeCode).comp polyDelimit) (polyRad [false])

theorem polyBpCode : IsPolyTime bpCode := by
  unfold bpCode
  exact polyAppend ((polyRowsOf.comp polyLadderCode).comp polyDelimit) (polyRad [false, false])

theorem movesCode_eq (xs : List (List Bool)) :
    movesCode (bitEncode xs) = bitEncode (closestInstMoves xs) := by
  unfold movesCode
  rw [rowsOf_eq, cubeCode_eq, uOf_eq, radCode_eq, closestInstMoves_eq]
  change _ = delimit (bitEncode _) ++ encodeNat _
  congr 1
  rw [show 2 * (OrCompose.compose xs).1 + 2 = 2 * ((OrCompose.compose xs).1 + 1) by omega,
    encodeNat_even _ (by omega)]
  rfl

theorem bpCode_eq (xs : List (List Bool)) :
    bpCode (bitEncode xs) = bitEncode (closestInstBreakpoint xs) := by
  unfold bpCode
  rw [rowsOf_eq, ladderCode_eq, uOf_eq, radCode_eq, closestInstBreakpoint_eq]
  change _ = delimit (bitEncode _) ++ encodeNat _
  congr 1
  rw [show 2 * (2 * (OrCompose.compose xs).1 + 2)
      = 2 * (2 * ((OrCompose.compose xs).1 + 1)) by omega,
    encodeNat_even _ (by omega), encodeNat_even _ (by omega)]
  rfl

/-- **The closest instance of the OR-composition, for the four move metrics, is computable in
polynomial time.** -/
theorem isPolyTime_closestInstMoves : IsPolyTime closestInstMoves :=
  polyEncoded polyMovesCode movesCode_eq

/-- **The closest instance of the OR-composition, for the breakpoint distance, is computable in
polynomial time.** -/
theorem isPolyTime_closestInstBreakpoint : IsPolyTime closestInstBreakpoint :=
  polyEncoded polyBpCode bpCode_eq

end Cslib.Complexity.PermutationConsensus.Machine
