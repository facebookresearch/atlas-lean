/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.Compare
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.KernelToAdvice

/-! # The OR-composition of dense CNF codes as a polynomial-time map

The code of the list `xs` of formulas is the sequence of the framed codes of its members. The
number of formulas, the width and the padding formulas are computed by indexed loops. -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability Cslib.Complexity.DenseSAT

/-- The loop of `g` over the frames of a string, with no argument. -/
def loopOn (g : List Bool → List Bool) (s : List Bool) : List Bool := idxLoop g (delimit s ++ [])

theorem polyLoopOn {g : List Bool → List Bool} (hg : IsPolyTime g) : IsPolyTime (loopOn g) := by
  unfold loopOn
  exact (polyAppend polyDelimit (polyConst [])).comp (polyIdxLoop hg)

theorem loopOn_blocks (g : List Bool → List Bool) (ps : List (List Bool)) :
    loopOn g (blocksOf ps) = loopSpec g ps [] := idxLoop_spec g ps []

theorem flatMap_range_const (a : List Bool) (n : ℕ) :
    (List.range n).flatMap (fun _ => a) = (List.replicate n a).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; simp

/-- The count of the items, in unary. -/
def cntU (s : List Bool) : List Bool := loopOn (fun _ => [true]) s

theorem polyCntU : IsPolyTime cntU := polyLoopOn (polyConst [true])

theorem cntU_eq (xs : List (List Bool)) : cntU (bitEncode xs) = List.replicate xs.length true := by
  unfold cntU
  rw [bitEncode_eq_blocksOf, loopOn_blocks, loopSpec, List.length_map]
  have : ∀ j ∈ List.range xs.length, termAt (fun _ => [true]) (xs.map bitEncode) [] j = [true] := by
    intro j hj
    have hj' : j < (xs.map bitEncode).length := by simpa using List.mem_range.mp hj
    have : (xs.map bitEncode)[j]? = some (xs.map bitEncode)[j] := List.getElem?_eq_getElem hj'
    simp [termAt, this]
  rw [List.flatMap_congr this]
  simp [flatMap_range_const]

/-- The count of the items in binary, produced at the last item. -/
def gLast (x : List Bool) : List Bool :=
  condCopy (negBits (ne (eAcc x)) ++ binSucc (eCb x))

theorem polyGLast : IsPolyTime gLast := by
  unfold gLast
  exact (polyAppend (polyEAcc.comp (polyNe.comp polyNegBits)) (polyECb.comp polyBinSucc)).comp
    polyCondCopy

/-- The number of items in binary. -/
def tBin (s : List Bool) : List Bool := loopOn gLast s

theorem polyTBin : IsPolyTime tBin := polyLoopOn polyGLast

theorem tBin_eq (xs : List (List Bool)) : tBin (bitEncode xs) = encodeNat xs.length := by
  unfold tBin
  rw [bitEncode_eq_blocksOf, loopOn_blocks, loopSpec, List.length_map]
  have hterm : ∀ j ∈ List.range xs.length, termAt gLast (xs.map bitEncode) [] j =
      if j + 1 = xs.length then encodeNat xs.length else [] := by
    intro j hj
    have hj' : j < xs.length := List.mem_range.mp hj
    have hj2 : j < (xs.map bitEncode).length := by simpa using hj'
    rw [show xs.map bitEncode = xs.map bitEncode from rfl, termAt_blocks _ xs _ _ hj']
    simp only [gLast, eAcc_pk, eCb_pk]
    by_cases hlast : j + 1 = xs.length
    · have : (xs.map bitEncode).drop (j + 1) = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [this, blocksOf_nil, ne_nil, negBits_single, binSucc_encodeNat]
      simp [condCopy_true, hlast]
    · obtain ⟨p, rest, hd⟩ : ∃ p rest, (xs.map bitEncode).drop (j + 1) = p :: rest := by
        have hlt : j + 1 < (xs.map bitEncode).length := by simp; omega
        exact ⟨(xs.map bitEncode)[j + 1], (xs.map bitEncode).drop (j + 2),
          List.drop_eq_getElem_cons hlt⟩
      rw [hd, ne_blocksOf_cons, negBits_single]
      simp [condCopy_false, hlast]
  rw [List.flatMap_congr hterm]
  cases hx : xs.length with
  | zero => rfl
  | succ m =>
    rw [List.range_succ, List.flatMap_append]
    have h1 : (List.range m).flatMap (fun j => if j + 1 = m + 1 then encodeNat (m + 1) else [])
        = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro j hj
      have := List.mem_range.mp hj
      have hne : ¬ (j + 1 = m + 1) := by omega
      simp only [hne, ite_false]
    rw [h1]
    simp

/-- A bit telling whether a string is nonempty. -/
def nzFlag : List Bool → List Bool :=
  scan (fun (_ : Bool) (_ : Bool) => (true, [])) (fun q => [q]) false

theorem polyNzFlag : IsPolyTime nzFlag := polyScan _ _ _

theorem nzFlag_eq (l : List Bool) : nzFlag l = [!l.isEmpty] := by
  have : ∀ l : List Bool, scan (fun (_ : Bool) (_ : Bool) => (true, ([] : List Bool)))
      (fun q => [q]) true l = [true] := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simpa [scan] using ih
  cases l with
  | nil => rfl
  | cons b l => simpa [nzFlag, scan] using this l

/-- The inner test: the formula in the item is longer than the position. -/
def gInW (x : List Bool) : List Bool :=
  condCopy (gtOf (fun y => unframeBits (eIt y)) eArg x ++ [true])

theorem polyGInW : IsPolyTime gInW := by
  unfold gInW
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hA : IsPolyTime fun y => unframeBits (eIt y) := polyEIt.comp hu
  have hG : IsPolyTime (gtOf (fun y => unframeBits (eIt y)) eArg) := polyGtOf hA polyEArg
  have h2 : IsPolyTime fun x => gtOf (fun y => unframeBits (eIt y)) eArg x ++ [true] :=
    polyAppend hG (polyConst [true])
  exact h2.comp polyCondCopy

/-- The outer test: some formula is longer than the position. -/
def gOutW (x : List Bool) : List Bool :=
  condCopy (nzFlag (idxLoop gInW (delimit (eArg x) ++ eCu x)) ++ [true])

theorem polyGOutW : IsPolyTime gOutW := by
  unfold gOutW
  have h0 : IsPolyTime fun x => delimit (eArg x) ++ eCu x :=
    polyAppend (polyEArg.comp polyDelimit) polyECu
  have h1 : IsPolyTime fun x => idxLoop gInW (delimit (eArg x) ++ eCu x) :=
    h0.comp (polyIdxLoop polyGInW)
  have h2 : IsPolyTime fun x => nzFlag (idxLoop gInW (delimit (eArg x) ++ eCu x)) ++ [true] :=
    polyAppend (h1.comp polyNzFlag) (polyConst [true])
  exact h2.comp polyCondCopy

/-- The width, in unary. -/
def wU (s : List Bool) : List Bool := idxLoop gOutW (delimit (bitEncode s) ++ s)

theorem polyWU : IsPolyTime wU := by
  unfold wU
  exact (polyAppend ((VerifierPoly.isPolyTime_bitEncode (α := List Bool)).comp polyDelimit)
    polyIdRaw).comp (polyIdxLoop polyGOutW)

theorem lt_widthOf_iff (xs : List (List Bool)) (p : ℕ) :
    p < OrCompose.widthOf xs ↔ ∃ x ∈ xs, p < x.length := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have := KernelToAdvice.widthOf_le (xs := xs) (m := p) (fun x hx => hcon x hx)
    omega
  · rintro ⟨x, hx, hp⟩
    exact lt_of_lt_of_le hp (ClosestSearch.length_le_widthOf hx)

theorem le_sum_words {l : List (List Bool)} {y : List Bool} (hy : y ∈ l) :
    6 * y.length + 1 ≤ (l.map fun y => 6 * y.length + 1).sum := by
  induction l with
  | nil => simp at hy
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | h
    · omega
    · have := ih h; omega

theorem widthOf_le_code (xs : List (List Bool)) : OrCompose.widthOf xs ≤ (bitEncode xs).length := by
  apply KernelToAdvice.widthOf_le
  intro x hx
  rw [KernelToAdvice.length_bitEncode_words]
  have h1 := le_sum_words hx
  omega

theorem flatMap_range_ite (N W : ℕ) (h : W ≤ N) :
    (List.range N).flatMap (fun p => if p < W then [true] else []) = List.replicate W true := by
  induction N, h using Nat.le_induction with
  | base =>
    have : ∀ p ∈ List.range W, (if p < W then [true] else []) = [true] := by
      intro p hp
      simp [List.mem_range.mp hp]
    rw [List.flatMap_congr this, flatMap_range_const]
    simp
  | succ N hN ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    have : ¬ (N < W) := by omega
    simp [this]

theorem inner_width (xs : List (List Bool)) (p : ℕ) :
    idxLoop gInW (delimit (bitEncode xs) ++ List.replicate p true) =
      xs.flatMap (fun x => if p < x.length then [true] else []) := by
  rw [bitEncode_eq_blocksOf xs, idxLoop_spec, loopSpec, List.length_map]
  apply flatMap_range_get
  intro j hj
  rw [termAt_blocks _ xs _ _ hj]
  simp only [gInW, eIt_pk, eArg_pk, gtOf_eq, unframeBits_encode, List.length_replicate]
  by_cases h : p < xs[j].length
  · simp [h, condCopy_true]
  · simp [h, condCopy_false]

theorem wU_eq (xs : List (List Bool)) : wU (bitEncode xs)
    = List.replicate (OrCompose.widthOf xs) true := by
  unfold wU
  rw [bitEncode_eq_blocksOf (bitEncode xs), idxLoop_spec, loopSpec, List.length_map]
  have hterm : ∀ p ∈ List.range (bitEncode xs).length,
      termAt gOutW ((bitEncode xs).map bitEncode) (bitEncode xs) p =
        if p < OrCompose.widthOf xs then [true] else [] := by
    intro p hp
    have hp' : p < (bitEncode xs).length := List.mem_range.mp hp
    rw [termAt_blocks _ (bitEncode xs) _ _ hp']
    simp only [gOutW, eArg_pk, eCu_pk]
    rw [inner_width, nzFlag_eq]
    by_cases h : p < OrCompose.widthOf xs
    · obtain ⟨x, hx, hpx⟩ := (lt_widthOf_iff xs p).mp h
      have hne : ¬ (xs.flatMap (fun x => if p < x.length then [true] else [])).isEmpty = true := by
        intro hemp
        rw [List.isEmpty_iff, List.flatMap_eq_nil_iff] at hemp
        have := hemp x hx
        simp [hpx] at this
      simp only [Bool.not_eq_true] at hne
      simp [h, hne, condCopy_true]
    · have hall : xs.flatMap (fun x => if p < x.length then [true] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x hx
        have : ¬ p < x.length := fun hh => h ((lt_widthOf_iff xs p).mpr ⟨x, hx, hh⟩)
        simp [this]
      simp [h, hall, condCopy_false]
  rw [List.flatMap_congr hterm]
  exact flatMap_range_ite _ _ (widthOf_le_code xs)

/-- The frame of the code of the padding formula `00`. -/
def dBlk : List Bool := delimit (bitEncode [false, false])

/-- The padding formulas: one for every tag that is no formula. -/
def gDummy (y : List Bool) : List Bool :=
  condCopy (negBits (gtOf (fun z => r0 (eArg z)) eCu y) ++
    condCopy (negBits (gtOf eCb (fun z => r1 (eArg z)) y) ++ dBlk))

theorem polyGDummy : IsPolyTime gDummy := by
  unfold gDummy
  have hA : IsPolyTime fun z => r0 (eArg z) := polyEArg.comp polyR0
  have hB : IsPolyTime fun z => r1 (eArg z) := polyEArg.comp polyR1
  have g1 : IsPolyTime (gtOf (fun z => r0 (eArg z)) eCu) := polyGtOf hA polyECu
  have g2 : IsPolyTime (gtOf eCb (fun z => r1 (eArg z))) := polyGtOf polyECb hB
  have h2 : IsPolyTime fun y => negBits (gtOf eCb (fun z => r1 (eArg z)) y) ++ dBlk :=
    polyAppend (g2.comp polyNegBits) (polyConst _)
  have h3 : IsPolyTime fun y => condCopy (negBits (gtOf eCb (fun z => r1 (eArg z)) y) ++ dBlk) :=
    h2.comp polyCondCopy
  have h4 : IsPolyTime fun y => negBits (gtOf (fun z => r0 (eArg z)) eCu y) ++
      condCopy (negBits (gtOf eCb (fun z => r1 (eArg z)) y) ++ dBlk) :=
    polyAppend (g1.comp polyNegBits) h3
  exact h4.comp polyCondCopy

/-- The padding formulas of the code `s`. -/
def dummyOf (s : List Bool) : List Bool :=
  idxLoop gDummy (delimit (bitEncode (s ++ s ++ [false, false])) ++
    (delimit (cntU s) ++ repBits 1 false (tBin s)))

theorem polyDummyOf : IsPolyTime dummyOf := by
  unfold dummyOf
  have h1 : IsPolyTime fun s => bitEncode (s ++ s ++ [false, false]) :=
    (polyAppend (polyAppend polyIdRaw polyIdRaw) (polyConst _)).comp
      (VerifierPoly.isPolyTime_bitEncode (α := List Bool))
  have h2 : IsPolyTime fun s => delimit (bitEncode (s ++ s ++ [false, false])) ++
      (delimit (cntU s) ++ repBits 1 false (tBin s)) :=
    polyAppend (h1.comp polyDelimit) (polyAppend (polyCntU.comp polyDelimit)
      (polyTBin.comp (polyRepBits 1 false)))
  exact h2.comp (polyIdxLoop polyGDummy)

theorem flatMap_range_window (lo hi : ℕ) (B : List Bool) :
    ∀ N, (List.range N).flatMap (fun k => if lo ≤ k ∧ k < hi then B else []) =
      (List.replicate (min N hi - lo) B).flatten := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases h : lo ≤ N ∧ N < hi
    · have e : min (N + 1) hi - lo = (min N hi - lo) + 1 := by omega
      rw [e, List.replicate_succ']
      simp [h]
    · have e : min (N + 1) hi - lo = min N hi - lo := by omega
      rw [e]
      simp [h]

theorem length_le_code (xs : List (List Bool)) : xs.length ≤ (bitEncode xs).length := by
  have := length_blocksOf_ge (xs.map bitEncode)
  rw [← bitEncode_eq_blocksOf] at this
  simpa using this

theorem pow_size_le (t : ℕ) : 2 ^ Nat.size t ≤ 2 * t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have := CompressionArith.two_pow_size_le t ht
    omega

theorem dummyOf_eq (xs : List (List Bool)) :
    dummyOf (bitEncode xs) =
      (List.replicate (2 ^ Nat.size xs.length - xs.length) dBlk).flatten := by
  unfold dummyOf
  rw [cntU_eq, tBin_eq, repBits_eq, bitEncode_eq_blocksOf,
    idxLoop_spec, loopSpec, List.length_map]
  set s := bitEncode xs with hs
  have hterm : ∀ k ∈ List.range (s ++ s ++ [false, false]).length,
      termAt gDummy ((s ++ s ++ [false, false]).map bitEncode)
        (delimit (List.replicate xs.length true) ++
          List.replicate (1 * (encodeNat xs.length).length) false) k =
        if xs.length ≤ k ∧ k < 2 ^ Nat.size xs.length then dBlk else [] := by
    intro k hk
    have hk' : k < (s ++ s ++ [false, false]).length := List.mem_range.mp hk
    rw [termAt_blocks _ (s ++ s ++ [false, false]) _ _ hk']
    simp only [gDummy, eArg_pk, eCu_pk, eCb_pk, r0_delimit, r1_delimit, gtOf_eq, negBits_single,
      List.length_replicate, MetaMathlibExt.BinaryNatEncoding.length_encodeNat, one_mul]
    have hsz : Nat.size k ≤ Nat.size xs.length ↔ k < 2 ^ Nat.size xs.length := Nat.size_le
    by_cases h1 : xs.length ≤ k
    · have hlt : ¬ k < xs.length := by omega
      by_cases h2 : Nat.size k ≤ Nat.size xs.length
      · have h2' := hsz.mp h2
        have h3 : ¬ Nat.size xs.length < Nat.size k := by omega
        simp [h1, h2', hlt, h3, condCopy_true]
      · have h2' : ¬ k < 2 ^ Nat.size xs.length := fun h => h2 (hsz.mpr h)
        have h3 : Nat.size xs.length < Nat.size k := by omega
        simp [h1, h2', hlt, h3, condCopy_true, condCopy_false]
    · have hlt : k < xs.length := by omega
      simp [h1, hlt, condCopy_false]
  rw [List.flatMap_congr hterm, flatMap_range_window]
  have hN : 2 ^ Nat.size xs.length ≤ (s ++ s ++ [false, false]).length := by
    have := pow_size_le xs.length
    have := length_le_code xs
    simp only [List.length_append, List.length_cons, List.length_nil, hs]
    omega
  rw [Nat.min_eq_right hN]

end Cslib.Complexity.PermutationConsensus.Machine
