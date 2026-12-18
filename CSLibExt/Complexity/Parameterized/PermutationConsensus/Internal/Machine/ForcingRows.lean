/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.RegLoop
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.VerifierPoly
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.MachineSpecs

/-! # The forcing rows as a polynomial-time map -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

theorem bitEncode_list_eq {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  simp [bitEncode_list_eq, List.flatMap_append]

theorem bitEncode_list_flatMap {α β : Type} [BitstringEncoding β] (l : List α) (f : α → List β) :
    bitEncode (l.flatMap f) = l.flatMap fun a => bitEncode (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, bitEncode_list_append, ih]

theorem bitEncode_list_map {α β : Type} [BitstringEncoding β] (l : List α) (f : α → β) :
    bitEncode (l.map f) = l.flatMap fun a => delimit (bitEncode (f a)) := by
  rw [bitEncode_list_eq, List.flatMap_map]

/-- The frame of a row: the code of a one-element list of rows. -/
def frameRow (r : List Bool) : List Bool := delimit (bitEncode r)

theorem polyFrameRow : IsPolyTime frameRow :=
  (VerifierPoly.isPolyTime_bitEncode (α := List Bool)).comp polyDelimit

theorem bitEncode_singleton_row (r : List Bool) : bitEncode [r] = frameRow r := by
  simp [bitEncode_list_eq, frameRow]

/-- Repeat the pattern of a bit `k` times for each bit of the input. -/
def repBits (k : ℕ) (b : Bool) : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), List.replicate k b)) (fun _ => []) ()

theorem polyRepBits (k : ℕ) (b : Bool) : IsPolyTime (repBits k b) := polyScan _ _ _

theorem repBits_replicate (k : ℕ) (b x : Bool) (m : ℕ) :
    repBits k b (List.replicate m x) = List.replicate (k * m) b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [repBits, List.replicate_succ, scan] at ih ⊢
    rw [ih, ← List.replicate_add, Nat.mul_succ]
    congr 1; omega

theorem length_repBits (k : ℕ) (b : Bool) (c : List Bool) :
    (repBits k b c).length = k * c.length := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    simp only [repBits, scan, List.length_append, List.length_replicate, List.length_cons] at ih ⊢
    rw [ih]; ring

/-- Rows given by a predicate on the position. -/
theorem map_range_pred (T : ℕ) (P : ℕ → Prop) [DecidablePred P] (l : List Bool)
    (hl : l.length = T) (h : ∀ q (hq : q < T), l[q]'(by omega) = decide (P q)) :
    (List.range T).map (fun q => decide (P q)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact (h q (by simpa using h1)).symm

theorem row_pair (N j : ℕ) (hj : j < N) (b : Bool) :
    (List.range (2 * N)).map (fun q => (decide (q / 2 = j)) == b) =
      List.replicate (2 * j) (!b) ++ (List.replicate 2 b
          ++ List.replicate (2 * (N - j - 1)) (!b)) := by
  apply List.ext_getElem
  · simp; omega
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.getElem_replicate,
      List.length_replicate]
    by_cases hq : q < 2 * j
    · have : q / 2 ≠ j := by omega
      simp [hq, this]
    · by_cases hq2 : q < 2 * j + 2
      · have : q / 2 = j := by omega
        simp [hq, this, show q - 2 * j < 2 by omega]
      · have : q / 2 ≠ j := by omega
        simp [hq, this, show ¬ (q - 2 * j < 2) by omega]

theorem repBits_eq (k : ℕ) (b : Bool) (c : List Bool) :
    repBits k b c = List.replicate (k * c.length) b := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    simp only [repBits, scan] at ih ⊢
    rw [ih, ← List.replicate_add, List.length_cons, Nat.mul_succ]
    congr 1; omega

theorem row_single (n j : ℕ) (hj : j < n) :
    (List.range (4 * (n + 1))).map (fun q => decide (q = 4 * j + 2)) =
      List.replicate (4 * j + 2) false ++
        (true :: List.replicate (4 * (n - j - 1) + 5) false) := by
  apply List.ext_getElem
  · simp; omega
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.getElem_replicate,
      List.length_replicate]
    by_cases hq : q < 4 * j + 2
    · simp [hq]; omega
    · by_cases hq2 : q = 4 * j + 2
      · simp [hq2]
      · have : ¬ (q - (4 * j + 2) = 0) := by omega
        simp [hq, hq2, List.getElem_cons, this]

theorem blocksOf_replicate_nil (N : ℕ) :
    blocksOf (List.replicate N ([] : List Bool)) = List.replicate N false := by
  induction N with
  | zero => rfl
  | succ N ih => simp [List.replicate_succ, ih, delimit]

theorem termAt_replicate (g : List Bool → List Bool) (N : ℕ) (arg : List Bool) (j : ℕ)
    (hj : j < N) :
    termAt g (List.replicate N []) arg j =
      g (pk [] (List.replicate j true) (encodeNat j) arg (List.replicate (N - (j + 1)) false)) := by
  have h1 : (List.replicate N ([] : List Bool))[j]? = some [] := by
    simp [hj]
  have h2 : blocksOf ((List.replicate N ([] : List Bool)).drop (j + 1)) =
      List.replicate (N - (j + 1)) false := by
    rw [List.drop_replicate, blocksOf_replicate_nil]
  simp only [termAt, h1, h2]
  rfl

/-- The two rows of the forcing pair `j`, in code. -/
def gPair (x : List Bool) : List Bool :=
  frameRow (repBits 2 false (eCu x) ++ ([true, true] ++ repBits 2 false (eAcc x))) ++
  frameRow (repBits 2 true (eCu x) ++ ([false, false] ++ repBits 2 true (eAcc x)))

theorem polyGPair : IsPolyTime gPair := by
  unfold gPair
  have hA : IsPolyTime fun x => repBits 2 false (eCu x) ++
      ([true, true] ++ repBits 2 false (eAcc x)) :=
    polyAppend (polyECu.comp (polyRepBits 2 false)) (polyAppend (polyConst _)
      (polyEAcc.comp (polyRepBits 2 false)))
  have hB : IsPolyTime fun x => repBits 2 true (eCu x) ++
      ([false, false] ++ repBits 2 true (eAcc x)) :=
    polyAppend (polyECu.comp (polyRepBits 2 true)) (polyAppend (polyConst _)
      (polyEAcc.comp (polyRepBits 2 true)))
  exact polyAppend (hA.comp polyFrameRow) (hB.comp polyFrameRow)

theorem gPair_pk (j m : ℕ) (cb arg : List Bool) :
    gPair (pk [] (List.replicate j true) cb arg (List.replicate m false)) =
      frameRow (List.replicate (2 * j) false ++ (List.replicate 2 true ++
        List.replicate (2 * m) false)) ++
      frameRow (List.replicate (2 * j) true ++ (List.replicate 2 false ++
        List.replicate (2 * m) true)) := by
  simp [gPair, repBits_eq]

/-- The single row `j` of the forcing rows, in code. -/
def gSingle (x : List Bool) : List Bool :=
  frameRow (repBits 4 false (eCu x) ++ ([false, false, true] ++
    (repBits 4 false (eAcc x) ++ [false, false, false, false, false])))

theorem polyGSingle : IsPolyTime gSingle := by
  unfold gSingle
  have hA : IsPolyTime fun x => repBits 4 false (eCu x) ++ ([false, false, true] ++
      (repBits 4 false (eAcc x) ++ [false, false, false, false, false])) :=
    polyAppend (polyECu.comp (polyRepBits 4 false)) (polyAppend (polyConst _)
      (polyAppend (polyEAcc.comp (polyRepBits 4 false)) (polyConst _)))
  exact hA.comp polyFrameRow

theorem gSingle_pk (j m : ℕ) (cb arg : List Bool) :
    gSingle (pk [] (List.replicate j true) cb arg (List.replicate m false)) =
      frameRow (List.replicate (4 * j + 2) false
          ++ (true :: List.replicate (4 * m + 5) false)) := by
  simp only [gSingle, eCu_pk, eAcc_pk, repBits_eq, List.length_replicate]
  congr 1
  have e1 : List.replicate (4 * j + 2) false = List.replicate (4 * j) false ++ [false, false] := by
    rw [List.replicate_add]; rfl
  have e2 : List.replicate (4 * m + 5) false =
      List.replicate (4 * m) false ++ [false, false, false, false, false] := by
    rw [List.replicate_add]; rfl
  rw [e1, e2]
  simp

/-- The code of the forcing rows from the raw bits of `u`. -/
def forcingCode (u : List Bool) : List Bool :=
  frameRow (repBits 4 false (u ++ [false])) ++
  (frameRow (repBits 4 true (u ++ [false])) ++
  (idxLoop gPair (delimit (repBits 2 false (u ++ [false])) ++ []) ++
  (idxLoop gSingle (delimit (repBits 1 false u) ++ []) ++
  (frameRow (repBits 4 false u ++ ([false] ++ ([true] ++ [false, false]))) ++
   frameRow (repBits 4 false u ++ ([false, false, false] ++ [true]))))))

theorem polyIdRaw : IsPolyTime (fun x : List Bool => x) := by
  have h := polyScan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) ()
  convert h using 1
  funext l
  induction l with
  | nil => rfl
  | cons b l ih => simpa [scan] using ih

set_option maxHeartbeats 2000000 in
-- the nested closure terms are slow to unify
theorem polyForcingCode : IsPolyTime forcingCode := by
  unfold forcingCode
  have hu1 : IsPolyTime fun u : List Bool => u ++ [false] :=
    polyAppend polyIdRaw (polyConst _)
  have hfr : ∀ (k : ℕ) (b : Bool), IsPolyTime fun u : List Bool =>
      frameRow (repBits k b (u ++ [false])) := fun k b =>
    (hu1.comp (polyRepBits k b)).comp polyFrameRow
  have hloop : ∀ (k : ℕ) {g : List Bool → List Bool}, IsPolyTime g →
      IsPolyTime fun u : List Bool => idxLoop g (delimit (repBits k false (u ++ [false])) ++ []) :=
    fun k g hg => ((((hu1.comp (polyRepBits k false)).comp polyDelimit).comp
      (polyAppend polyIdRaw (polyConst []))).comp (polyIdxLoop hg))
  have hloop' : IsPolyTime fun u : List Bool => idxLoop gSingle (delimit (repBits 1 false u)
      ++ []) :=
    ((((polyRepBits 1 false).comp polyDelimit).comp
      (polyAppend polyIdRaw (polyConst []))).comp (polyIdxLoop polyGSingle))
  have hra : IsPolyTime fun u : List Bool => frameRow (repBits 4 false u ++
      ([false] ++ ([true] ++ [false, false]))) :=
    (polyAppend (polyRepBits 4 false) (polyConst _)).comp polyFrameRow
  have hrb : IsPolyTime fun u : List Bool => frameRow (repBits 4 false u ++
      ([false, false, false] ++ [true])) :=
    (polyAppend (polyRepBits 4 false) (polyConst _)).comp polyFrameRow
  exact polyAppend (hfr 4 false) (polyAppend (hfr 4 true) (polyAppend (hloop 2 polyGPair)
    (polyAppend hloop' (polyAppend hra hrb))))

theorem forcingCode_pair (u : List Bool) :
    idxLoop gPair (delimit (repBits 2 false (u ++ [false])) ++ []) =
      bitEncode ((List.range (2 * (u.length + 1))).flatMap (fun P =>
        [(List.range (4 * (u.length + 1))).map (fun q => decide (q / 2 = P)),
          (List.range (4 * (u.length + 1))).map (fun q => !decide (q / 2 = P))])) := by
  have hN : repBits 2 false (u ++ [false]) = List.replicate (2 * (u.length + 1)) false := by
    rw [repBits_eq]; simp
  rw [hN, ← blocksOf_replicate_nil, idxLoop_spec, loopSpec, List.length_replicate,
    bitEncode_list_flatMap]
  apply List.flatMap_congr
  intro P hP
  have hP' : P < 2 * (u.length + 1) := List.mem_range.mp hP
  rw [termAt_replicate _ _ _ _ hP', gPair_pk]
  have hT : 4 * (u.length + 1) = 2 * (2 * (u.length + 1)) := by ring
  rw [hT]
  have h1 : (List.range (2 * (2 * (u.length + 1)))).map (fun q => decide (q / 2 = P)) =
      List.replicate (2 * P) false ++ (List.replicate 2 true ++
        List.replicate (2 * (2 * (u.length + 1) - (P + 1))) false) := by
    have := row_pair (2 * (u.length + 1)) P hP' true
    simpa [Nat.sub_sub] using this
  have h2 : (List.range (2 * (2 * (u.length + 1)))).map (fun q => !decide (q / 2 = P)) =
      List.replicate (2 * P) true ++ (List.replicate 2 false ++
        List.replicate (2 * (2 * (u.length + 1) - (P + 1))) true) := by
    have := row_pair (2 * (u.length + 1)) P hP' false
    simpa [Nat.sub_sub] using this
  rw [h1, h2]
  simp [bitEncode_list_eq, frameRow]

theorem forcingCode_single (u : List Bool) :
    idxLoop gSingle (delimit (repBits 1 false u) ++ []) =
      bitEncode ((List.range u.length).map (fun j =>
        (List.range (4 * (u.length + 1))).map (fun q => decide (q = 4 * j + 2)))) := by
  have hN : repBits 1 false u = List.replicate u.length false := by
    rw [repBits_eq]; simp
  rw [hN, ← blocksOf_replicate_nil, idxLoop_spec, loopSpec, List.length_replicate,
    bitEncode_list_map]
  apply List.flatMap_congr
  intro j hj
  have hj' : j < u.length := List.mem_range.mp hj
  rw [termAt_replicate _ _ _ _ hj', gSingle_pk, row_single u.length j hj']
  congr 4

theorem forcingCode_eq (u : List Bool) : forcingCode u = bitEncode (forcingRowsFn u) := by
  unfold forcingCode forcingRowsFn
  dsimp only
  rw [forcingCode_pair, forcingCode_single]
  have hz : repBits 4 false (u ++ [false]) = List.replicate (4 * (u.length + 1)) false := by
    rw [repBits_eq]; simp
  have ho : repBits 4 true (u ++ [false]) = List.replicate (4 * (u.length + 1)) true := by
    rw [repBits_eq]; simp
  have hA : repBits 4 false u ++ ([false] ++ ([true] ++ [false, false])) =
      (List.range (4 * (u.length + 1))).map (fun q => decide (q = 4 * u.length + 1)) := by
    rw [repBits_eq, show 4 * (u.length + 1) = (4 * u.length + 1) + 3 by ring, List.range_add,
      List.map_append]
    have h1 : (List.range (4 * u.length + 1)).map
        (fun q => decide (q = 4 * u.length + 1)) = List.replicate (4 * u.length + 1) false := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, ?_⟩
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp hq
      simp; omega
    rw [h1]
    simp [List.replicate_add, List.range_succ]
  have hB : repBits 4 false u ++ ([false, false, false] ++ [true]) =
      (List.range (4 * (u.length + 1))).map (fun q => decide (q = 4 * u.length + 3)) := by
    rw [repBits_eq, show 4 * (u.length + 1) = (4 * u.length + 3) + 1 by ring, List.range_add,
      List.map_append]
    have h1 : (List.range (4 * u.length + 3)).map
        (fun q => decide (q = 4 * u.length + 3)) = List.replicate (4 * u.length + 3) false := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, ?_⟩
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp hq
      simp; omega
    rw [h1]
    simp [List.replicate_add, List.range_succ]
  rw [hz, ho, hA, hB]
  simp only [bitEncode_list_append]
  simp [bitEncode_list_eq, frameRow]

/-- **The forcing rows are computable in polynomial time.** -/
theorem isPolyTime_forcingRowsFn : IsPolyTime forcingRowsFn := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyEncoded (hu.comp polyForcingCode) ?_
  intro u
  simp only [Function.comp_apply, unframeBits_encode, forcingCode_eq]

end Cslib.Complexity.PermutationConsensus.Machine
