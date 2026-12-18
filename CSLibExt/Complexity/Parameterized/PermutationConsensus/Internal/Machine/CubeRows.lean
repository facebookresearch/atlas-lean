/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.ForcingRows

/-! # The permutation rows of binary rows as a polynomial-time map -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

theorem bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

theorem bitEncode_eq_blocksOf {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = blocksOf (l.map bitEncode) := by
  change ((l.map bitEncode).map delimit).flatten = _
  rfl

/-- Negate every bit. -/
def negBits : List Bool → List Bool :=
  scan (fun (_ : Unit) (b : Bool) => ((), [!b])) (fun _ => []) ()

theorem polyNegBits : IsPolyTime negBits := polyScan _ _ _

theorem negBits_single (b : Bool) : negBits [b] = [!b] := by
  simp [negBits, scan]

/-- The letters of position `j` for the bit in the item: `2j+1, 2j+2`, exchanged when set. -/
def gCube (x : List Bool) : List Bool :=
  condCopy (eIt x ++ (delimit (false :: binSucc (eCb x)) ++ delimit (true :: eCb x))) ++
  condCopy (negBits (eIt x) ++ (delimit (true :: eCb x) ++ delimit (false :: binSucc (eCb x))))

theorem polyGCube : IsPolyTime gCube := by
  unfold gCube
  have hF1 : IsPolyTime fun x => delimit (true :: eCb x) :=
    (polyAppend (polyConst [true]) polyECb).comp polyDelimit
  have hF2 : IsPolyTime fun x => delimit (false :: binSucc (eCb x)) :=
    (polyAppend (polyConst [false]) (polyECb.comp polyBinSucc)).comp polyDelimit
  exact polyAppend ((polyAppend polyEIt (polyAppend hF2 hF1)).comp polyCondCopy)
    ((polyAppend (polyEIt.comp polyNegBits) (polyAppend hF1 hF2)).comp polyCondCopy)

theorem gCube_pk (b : Bool) (cu : List Bool) (j : ℕ) (arg rest : List Bool) :
    gCube (pk [b] cu (encodeNat j) arg rest) =
      bitEncode (if b then [2 * j + 2, 2 * j + 1] else [2 * j + 1, 2 * j + 2]) := by
  have h1 : encodeNat (2 * j + 1) = true :: encodeNat j := encodeNat_odd j
  have h2 : encodeNat (2 * j + 2) = false :: binSucc (encodeNat j) := by
    rw [binSucc_encodeNat, show 2 * j + 2 = 2 * (j + 1) by omega,
      encodeNat_even (j + 1) (by omega)]
  cases b
  · simp [gCube, negBits_single, condCopy_true, condCopy_false, bitEncode_list_eq, h1, h2]
  · simp [gCube, negBits_single, condCopy_true, condCopy_false, bitEncode_list_eq, h1, h2]

theorem flatMap_range_get {α : Type} (l : List α) (f : α → List Bool) :
    ∀ (T : ℕ → List Bool), (∀ j (hj : j < l.length), T j = f l[j]) →
      (List.range l.length).flatMap T = l.flatMap f := by
  induction l with
  | nil => intro T _; rfl
  | cons a l ih =>
    intro T h
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons, h 0 (by simp)]
    congr 1
    exact ih (fun j => T (j + 1)) (fun j hj => h (j + 1) (by simpa using hj))

theorem termAt_blocks {α : Type} [BitstringEncoding α] (g : List Bool → List Bool) (l : List α)
    (arg : List Bool) (j : ℕ) (hj : j < l.length) :
    termAt g (l.map bitEncode) arg j =
      g (pk (bitEncode l[j]) (List.replicate j true) (encodeNat j) arg
        (blocksOf ((l.map bitEncode).drop (j + 1)))) := by
  have : (l.map bitEncode)[j]? = some (bitEncode l[j]) := by simp [hj]
  simp only [termAt, this]
  rfl

theorem cubeInner_eq (r : List Bool) :
    idxLoop gCube (delimit (bitEncode r) ++ []) = bitEncode (cubeWord r) := by
  rw [bitEncode_eq_blocksOf, idxLoop_spec, loopSpec, List.length_map, cubeWord,
    bitEncode_list_flatMap]
  apply List.flatMap_congr
  intro j hj
  have hj' : j < r.length := List.mem_range.mp hj
  rw [termAt_blocks _ _ _ _ hj', bitEncode_bool, gCube_pk]
  simp [hj']

/-- The code of the words of a list of rows. -/
def gOut (x : List Bool) : List Bool := delimit (idxLoop gCube (delimit (eIt x) ++ []))

theorem polyGOut : IsPolyTime gOut := by
  unfold gOut
  exact ((polyAppend (polyEIt.comp polyDelimit) (polyConst [])).comp
    (polyIdxLoop polyGCube)).comp polyDelimit

/-- The code of the permutation rows of the rows coded by `s`. -/
def cubeCode (s : List Bool) : List Bool := idxLoop gOut (delimit s ++ [])

theorem polyCubeCode : IsPolyTime cubeCode := by
  unfold cubeCode
  exact (polyAppend (polyDelimit) (polyConst [])).comp (polyIdxLoop polyGOut)

theorem cubeCode_eq (rows : List (List Bool)) :
    cubeCode (bitEncode rows) = bitEncode (cubeRowsFn rows) := by
  unfold cubeCode cubeRowsFn
  rw [bitEncode_eq_blocksOf, idxLoop_spec, loopSpec, List.length_map, bitEncode_list_map]
  apply flatMap_range_get
  intro j hj
  rw [termAt_blocks _ _ _ _ hj]
  simp only [gOut, eIt_pk]
  rw [cubeInner_eq]

/-- **The permutation rows of binary rows are computable in polynomial time.** -/
theorem isPolyTime_cubeRowsFn : IsPolyTime cubeRowsFn :=
  polyEncoded polyCubeCode cubeCode_eq

end Cslib.Complexity.PermutationConsensus.Machine
