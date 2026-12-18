/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StaffSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# STAFF SCHEDULING belongs to NP

This module proves `staffScheduling_mem_NP`: the decision problem STAFF SCHEDULING belongs to NP.

A certificate for an instance with schedules $c_1, \dots, c_r$ and requirements
$R_1, \dots, R_m$ gives, in binary, a number $f_i$ of workers for each schedule $c_i$, the coverage
$T_j = \sum_{i : c_{i, j} = 1} f_i$ of each period $j$, and the total $\sum_i f_i$. For a
yes-instance with $n$ workers every $f_i$, $T_j$ and the total is at most $n$, so the certificate
has length $O(|x|^2)$ for an instance $x$.

The verifier reads the instance and the certificate as raw bit strings. It checks that the instance
decodes and is well-formed with the frame loops of `Cslib.Complexity.PolynomialEncoding.FrameLoop`:
comparisons of binary numbers (`polyNatLt`), the schedules checked one at a time (`polyAllF`), and
counts of bits and of entries (`polyFrameCountEq`). The SUBSET-SUM certificate check
`Cslib.Complexity.Karp.SSVerify.ssCheck` does all the arithmetic: given a list of numbers, a target
and a mask, it checks that the numbers that the mask selects sum to the target. With the mask of all
ones it checks the total, which must be at most $n$. Then the verifier scans the periods one at a
time (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate` of a polynomial-time step on a raw
state). The first bits of the schedules form the mask of the current period: `ssCheck` checks that
the numbers of workers it selects sum to the claimed coverage, which must be at least the
requirement. A finite-state map over the schedules
(`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`) then removes their first bits.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StaffScheduling

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Computability (decodeNat encodeNat)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

/-! ### Polynomial-time maps on raw bit strings -/

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyPairOf {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

private theorem bitEncode_bits_append (x y : List Bool) :
    bitEncode (x ++ y) = bitEncode x ++ bitEncode y := by
  change (((x ++ y).map bitEncode).map delimit).flatten =
    ((x.map bitEncode).map delimit).flatten ++ ((y.map bitEncode).map delimit).flatten
  simp

private theorem polyToRaw : IsPolyTime (fun q : List Bool × List Bool => delimit q.1 ++ q.2) := by
  have hc : IsPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, y⟩
    change field true true (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
    rw [field_delimit, bitEncode_bits_append]
    simp
  exact polyDelimit.map_fst.comp hc

private theorem polyAnd {p q : List Bool → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s && q s) :=
  combine Bool.and hp hq

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) : IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

private theorem polySsCheck {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => ssCheck (a s) (b s)) :=
  (polyPairOf ha hb).comp isPolyTime_ssCheck

/-! ### Fields of raw tuples -/

-- The fields of a raw tuple `delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))`.
private def fld0 (s : List Bool) : List Bool := firstFrame s

private def fld1 (s : List Bool) : List Bool := firstFrame (afterFrame s)

private def fld2 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame s))

private def fld3 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame s)))

private def rest3 (s : List Bool) : List Bool := afterFrame (afterFrame (afterFrame s))

private def rest4 (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame s)))

private theorem fields_tuple (a b c d e : List Bool) :
    fld0 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = a ∧
      fld1 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = b ∧
      fld2 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = c ∧
      fld3 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = d ∧
      rest4 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = e := by
  simp [fld0, fld1, fld2, fld3, rest4]

private theorem polyFld0 : IsPolyTime fld0 := polyFirstFrame

private theorem polyFld1 : IsPolyTime fld1 := polyAfterFrame.comp polyFirstFrame

private theorem polyFld2 : IsPolyTime fld2 :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyRest3 : IsPolyTime rest3 :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyFld3 : IsPolyTime fld3 := polyRest3.comp polyFirstFrame

private theorem polyRest4 : IsPolyTime rest4 := polyRest3.comp polyAfterFrame

/-! ### Raw lists of schedules -/

private theorem encode_cons (b : Bool) (c : List Bool) :
    bitEncode (b :: c) = true :: b :: false :: bitEncode c := rfl

/-- The raw encoding of a list of schedules, a frame for each schedule. -/
private def frames (cs : List (List Bool)) : List Bool := ((cs.map bitEncode).map delimit).flatten

private theorem frames_cons (c : List Bool) (cs : List (List Bool)) :
    frames (c :: cs) = delimit (bitEncode c) ++ frames cs := rfl

-- The scan of first bits. State `0` starts a frame, `1` and `2` read up to the first bit of the
-- schedule, `3` reads that bit, and `4` and `5` skip the rest of the frame. An empty schedule
-- gives `false`.
private def headStep : Fin 6 → Bool → Fin 6 × List Bool
  | 0, true => (1, [])
  | 0, false => (0, [false])
  | 1, _ => (2, [])
  | 2, true => (3, [])
  | 2, false => (0, [false])
  | 3, b => (4, [b])
  | 4, true => (5, [])
  | 4, false => (0, [])
  | _, _ => (4, [])

/-- The first bit of each schedule of a raw list of schedules. -/
private def heads (s : List Bool) : List Bool := scan headStep (fun _ => []) 0 s

private theorem scan_headStep_skip (ys rest : List Bool) :
    scan headStep (fun _ => []) 4 (delimit ys ++ rest) = scan headStep (fun _ => []) 0 rest := by
  induction ys with
  | nil => simp [delimit, scan, headStep]
  | cons y ys ih => simpa [delimit, scan, headStep] using ih

private theorem heads_frames (cs : List (List Bool)) :
    heads (frames cs) = cs.map fun c => c.headD false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [frames_cons, List.map_cons, ← ih]
    cases c with
    | nil =>
      have h : delimit (bitEncode ([] : List Bool)) = [false] := rfl
      rw [h]
      simp [heads, scan, headStep]
    | cons b c =>
      rw [encode_cons]
      have h : delimit (true :: b :: false :: bitEncode c) =
          true :: true :: true :: b :: delimit (false :: bitEncode c) := rfl
      rw [h]
      simp only [heads, List.cons_append, scan, headStep, List.nil_append, List.headD_cons]
      rw [scan_headStep_skip]

-- Drop the first three bits of a payload, which encode the first bit of a schedule.
private def dropStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, _ => (1, [])
  | 1, _ => (2, [])
  | 2, _ => (3, [])
  | _, b => (3, [b])

private theorem scan_dropStep_copy (l : List Bool) : scan dropStep (fun _ => []) 3 l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [scan, dropStep] using ih

private theorem scan_dropStep (c : List Bool) :
    scan dropStep (fun _ => []) 0 (bitEncode c) = bitEncode c.tail := by
  cases c with
  | nil => rfl
  | cons b c =>
    rw [encode_cons]
    simpa [scan, dropStep] using scan_dropStep_copy (bitEncode c)

/-- Remove the first bit of each schedule of a raw list of schedules. -/
private def dropHeads : List Bool → List Bool := frameMap dropStep (fun _ => []) 0

private theorem dropHeads_frames (cs : List (List Bool)) :
    dropHeads (frames cs) = frames (cs.map List.tail) := by
  rw [dropHeads, frames, frameMap_frames, frames, List.map_map, List.map_map, List.map_map]
  congr 2
  funext c
  simp [scan_dropStep]

private theorem length_frames_tail (cs : List (List Bool)) :
    (frames (cs.map List.tail)).length ≤ (frames cs).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, frames_cons, frames_cons]
    simp only [List.length_append, length_delimit, length_bitEncode_bits, List.length_tail]
    omega

-- Keep, of the raw encoding of a schedule, the frames of its true bits.
private def trueStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, _ => (1, [])
  | 1, b => (if b then 2 else 3, [])
  | 2, _ => (0, [true, true, false])
  | _, _ => (0, [])

private def trues (s : List Bool) : List Bool := scan trueStep (fun _ => []) 0 s

private theorem trues_encode (c : List Bool) : trues (bitEncode c) = bitEncode (c.filter id) := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [encode_cons]
    cases b
    · simpa [trues, scan, trueStep] using ih
    · simp only [trues] at ih
      simp [trues, scan, trueStep, ih, encode_cons]

-- The mask of all ones, as long as its argument.
private def ones (s : List Bool) : List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) () s

private theorem ones_eq (s : List Bool) : ones s = List.replicate s.length true := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [ones] at ih
    simp [ones, scan, ih, List.replicate_succ]

private theorem frameCountEq_frames (d : List Bool) (ps : List (List Bool)) :
    frameCountEq d ((ps.map delimit).flatten) = decide (ps.length = decodeNat d) := by
  simp [frameCountEq, undelimitBlocks_flatten_delimit]

private theorem frameCountEq_encode (d c : List Bool) :
    frameCountEq d (bitEncode c) = decide (c.length = decodeNat d) := by
  change frameCountEq d (((c.map bitEncode).map delimit).flatten) = _
  rw [frameCountEq_frames, List.length_map]

/-! ### Well-formedness on raw instances -/

-- The checks of one raw schedule `c` in the context `delimit m ++ k`: `c` has `m` bits, `k` of
-- them true.
private def schedOK (ctx c : List Bool) : Bool :=
  frameCountEq (firstFrame ctx) c && frameCountEq (afterFrame ctx) (trues c)

/-- Well-formedness of a raw instance `delimit m ++ (delimit k ++ (delimit C ++ (delimit R ++
n)))`. -/
private def wfRaw (x : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (fld0 x)) && decide (decodeNat [] < decodeNat (fld1 x)) &&
    !decide (decodeNat (fld0 x) < decodeNat (fld1 x)) &&
    allF schedOK (delimit (fld0 x) ++ fld1 x) (fld2 x) && frameCountEq (fld0 x) (fld3 x)

private theorem polyWfRaw : IsPolyTime wfRaw := by
  have hP : IsPolyTime fun s => schedOK (firstFrame s) (afterFrame s) :=
    polyAnd (polyFrameCountEq (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFrameCountEq (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp (polyScan _ _ _)))
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyNatLt (polyConst []) polyFld0)
    (polyNatLt (polyConst []) polyFld1)) (polyNotB (polyNatLt polyFld0 polyFld1)))
    (polyAllF hP (polyPack polyFld0 polyFld1) polyFld2)) (polyFrameCountEq polyFld0 polyFld3)

private theorem count_true_eq (c : List Bool) : c.count true = (c.filter id).length := by
  rw [List.count_eq_length_filter]
  congr 2

private theorem decodeNat_nil : decodeNat [] = 0 := rfl

private theorem wfRaw_iff (mR kR nR : List Bool) (cs rr : List (List Bool)) :
    wfRaw (delimit mR ++ (delimit kR ++ (delimit (frames cs) ++
        (delimit (rr.map delimit).flatten ++ nR)))) = true ↔
      WellFormed (decodeNat mR, decodeNat kR, cs, rr.map decodeNat, decodeNat nR) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := fields_tuple mR kR (frames cs) (rr.map delimit).flatten nR
  have hall : allF schedOK (delimit mR ++ kR) (frames cs) =
      cs.all fun c => decide (c.length = decodeNat mR) &&
        decide ((c.filter id).length = decodeNat kR) := by
    simp only [frames, allF, undelimitBlocks_flatten_delimit, List.all_map]
    congr 1
    funext c
    simp [schedOK, frameCountEq_encode, trues_encode]
  simp only [wfRaw, h0, h1, h2, h3, hall, frameCountEq_frames, WellFormed, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true,
    List.length_map, count_true_eq, decodeNat_nil]
  tauto

/-! ### The period loop -/

/-- The state of the period loop: the verdict so far, the raw schedules without the bits of the
periods already read, the raw coverages and the raw requirements still to read, and the raw
numbers of workers. -/
private def lay (V CR TL RR FL : List Bool) : List Bool :=
  delimit V ++ (delimit CR ++ (delimit TL ++ (delimit RR ++ FL)))

private theorem fields_lay (V CR TL RR FL : List Bool) :
    fld0 (lay V CR TL RR FL) = V ∧ fld1 (lay V CR TL RR FL) = CR ∧ fld2 (lay V CR TL RR FL) = TL ∧
      fld3 (lay V CR TL RR FL) = RR ∧ rest4 (lay V CR TL RR FL) = FL :=
  fields_tuple V CR TL RR FL

/-- The check of one period, with raw schedules `CR`, raw coverage `T`, raw requirement `r` and raw
numbers of workers `FL`: the numbers that the first bits of the schedules select sum to `T`, and
`T` is at least `r`. -/
private def periodOK (CR T r FL : List Bool) : Bool :=
  ssCheck (delimit T ++ FL) (heads CR) && !decide (decodeNat T < decodeNat r)

private def stepRaw (s : List Bool) : List Bool :=
  lay [(fld0 s).headD false && periodOK (fld1 s) (firstFrame (fld2 s)) (firstFrame (fld3 s))
      (rest4 s)]
    (dropHeads (fld1 s)) (afterFrame (fld2 s)) (afterFrame (fld3 s)) (rest4 s)

/-- A requirement is left and `stepRaw` does not lengthen the state. The bound holds on every
well-formed state, and it makes `step` meet the length condition of `IsPolyTime.iterate`. -/
private def canStep (s : List Bool) : Bool :=
  !(fld3 s).isEmpty && decide ((stepRaw s).length ≤ s.length)

private def step (s : List Bool) : List Bool := if canStep s then stepRaw s else s

private theorem polyPeriodOK {c t r f : List Bool → List Bool} (hc : IsPolyTime c)
    (ht : IsPolyTime t) (hr : IsPolyTime r) (hf : IsPolyTime f) :
    IsPolyTime fun s => periodOK (c s) (t s) (r s) (f s) :=
  polyAnd (polySsCheck (polyPack ht hf) (hc.comp (polyScan _ _ _))) (polyNotB (polyNatLt ht hr))

private theorem polyStepRaw : IsPolyTime stepRaw := by
  have hT := polyFld2.comp polyFirstFrame
  have hR := polyFld3.comp polyFirstFrame
  have hV : IsPolyTime fun s => [(fld0 s).headD false &&
      periodOK (fld1 s) (firstFrame (fld2 s)) (firstFrame (fld3 s)) (rest4 s)] :=
    polyBit (polyAnd (polyHead polyFld0) (polyPeriodOK polyFld1 hT hR polyRest4))
  exact polyPack hV (polyPack (polyFld1.comp (polyFrameMap _ _ _))
    (polyPack (polyFld2.comp polyAfterFrame) (polyPack (polyFld3.comp polyAfterFrame) polyRest4)))

private theorem polyStep : IsPolyTime step := by
  have hc : IsPolyTime canStep :=
    polyAnd (polyNotB (polyFld3.comp polyIsEmpty))
      ((polyPairOf polyId polyStepRaw).comp polyLengthLe)
  exact polyIte hc polyStepRaw polyId

private theorem length_step (s : List Bool) : (step s).length ≤ s.length := by
  unfold step
  cases h : canStep s
  · simp
  · have := h
    simp only [canStep, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa using this.2

private theorem step_cons (v : Bool) (cs : List (List Bool)) (TL r rest FL : List Bool) :
    step (lay [v] (frames cs) TL (delimit r ++ rest) FL) =
      lay [v && periodOK (frames cs) (firstFrame TL) r FL] (frames (cs.map List.tail))
        (afterFrame TL) rest FL := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := fields_lay [v] (frames cs) TL (delimit r ++ rest) FL
  have hraw : stepRaw (lay [v] (frames cs) TL (delimit r ++ rest) FL) =
      lay [v && periodOK (frames cs) (firstFrame TL) r FL] (frames (cs.map List.tail))
        (afterFrame TL) rest FL := by
    simp only [stepRaw, h0, h1, h2, h3, h4, dropHeads_frames, firstFrame_delimit,
      afterFrame_delimit, List.headD_cons]
  have hlen : (stepRaw (lay [v] (frames cs) TL (delimit r ++ rest) FL)).length ≤
      (lay [v] (frames cs) TL (delimit r ++ rest) FL).length := by
    rw [hraw]
    have := length_frames_tail cs
    have := length_afterFrame_le TL
    simp only [lay, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  have hne : (delimit r ++ rest).isEmpty = false := by cases r <;> rfl
  have hc : canStep (lay [v] (frames cs) TL (delimit r ++ rest) FL) = true := by
    simp only [canStep, h3, hne, Bool.not_false, Bool.true_and, decide_eq_true_eq]
    exact hlen
  simp [step, hc, hraw]

private theorem step_nil (V CR TL FL : List Bool) :
    step (lay V CR TL [] FL) = lay V CR TL [] FL := by
  have hc : canStep (lay V CR TL [] FL) = false := by
    simp [canStep, (fields_lay V CR TL [] FL).2.2.2.1]
  simp [step, hc]

/-- The verdict of the period loop on schedules `cs`, raw requirements `rs`, raw coverages `TL`
and raw numbers of workers `FL`. -/
private def verdict : List (List Bool) → List (List Bool) → List Bool → List Bool → Bool
  | _, [], _, _ => true
  | cs, r :: rs, TL, FL =>
    periodOK (frames cs) (firstFrame TL) r FL && verdict (cs.map List.tail) rs (afterFrame TL) FL

private theorem map_drop_zero (cs : List (List Bool)) : cs.map (List.drop 0) = cs := by
  induction cs <;> simp_all

private theorem map_tail_drop (cs : List (List Bool)) (n : ℕ) :
    (cs.map List.tail).map (List.drop n) = cs.map (List.drop (n + 1)) := by
  simp [List.map_map, Function.comp_def, List.drop_tail]

private theorem step_iterate (FL : List Bool) :
    ∀ (rs cs : List (List Bool)) (v : Bool) (TL : List Bool) (N : ℕ), rs.length ≤ N →
      step^[N] (lay [v] (frames cs) TL (rs.map delimit).flatten FL) =
        lay [v && verdict cs rs TL FL] (frames (cs.map (List.drop rs.length)))
          (afterFrame^[rs.length] TL) [] FL := by
  intro rs
  induction rs with
  | nil =>
    intro cs v TL N _
    simpa [verdict, map_drop_zero] using Function.iterate_fixed (step_nil [v] (frames cs) TL FL) N
  | cons r rs ih =>
    intro cs v TL N hN
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, step_cons,
      ih _ _ _ N (by simpa using hN), map_tail_drop, ← Function.iterate_succ_apply]
    simp [verdict, Bool.and_assoc]

private theorem verdict_iff : ∀ (rs cs : List (List Bool)) (TL FL : List Bool),
    verdict cs rs TL FL = true ↔ ∀ (j : ℕ) (hj : j < rs.length),
      periodOK (frames (cs.map (List.drop j))) (firstFrame (afterFrame^[j] TL)) rs[j] FL = true
  | [], _, _, _ => by simp [verdict]
  | r :: rs, cs, TL, FL => by
    rw [verdict, Bool.and_eq_true, verdict_iff rs]
    constructor
    · rintro ⟨h0, h⟩ j hj
      cases j with
      | zero =>
        rw [List.getElem_cons_zero, map_drop_zero, Function.iterate_zero_apply]
        exact h0
      | succ j =>
        have := h j (by simpa using hj)
        rw [map_tail_drop, ← Function.iterate_succ_apply] at this
        rw [List.getElem_cons_succ]
        exact this
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · have := h 0 (by simp)
        rwa [List.getElem_cons_zero, map_drop_zero, Function.iterate_zero_apply] at this
      · rw [map_tail_drop, ← Function.iterate_succ_apply]
        have := h (j + 1) (by simpa using hj)
        rwa [List.getElem_cons_succ] at this

/-- The period loop, run on its initial state for enough steps to read every requirement. -/
private def finP (s : List Bool) : List Bool := step^[(bitEncode s).length + 1] s

private theorem polyFinP : IsPolyTime finP :=
  IsPolyTime.iterate polyStep 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_step s
    omega)

private theorem finP_frames (cs rs : List (List Bool)) (TL FL : List Bool) :
    (fld0 (finP (lay [true] (frames cs) TL (rs.map delimit).flatten FL))).headD false =
      verdict cs rs TL FL := by
  rw [finP, step_iterate]
  · simp [(fields_lay _ _ _ _ _).1]
  · rw [length_bitEncode_bits]
    have := length_le_length_flatten_delimit rs
    simp only [lay, List.length_append, length_delimit]
    omega

/-! ### Decoding raw instances -/

private theorem decode_nat (p : List Bool) : bitDecode (α := ℕ) p = some (decodeNat p) := rfl

-- A list decodes only from the encoding of its value when its entries do.
private theorem eq_encode_of_decode_list {α : Type} [BitstringEncoding α]
    (henc : ∀ (p : List Bool) (a : α), bitDecode p = some a → p = bitEncode a)
    {x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as) :
    x = bitEncode as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  change (bs.map delimit).flatten = ((as.map bitEncode).map delimit).flatten
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    rw [List.map_cons, List.flatten_cons, ih, henc _ _ hba]
    rfl

private theorem eq_encode_of_decode_bool (p : List Bool) (b : Bool)
    (h : bitDecode (α := Bool) p = some b) : p = bitEncode b :=
  bool_eq_of_decode h

-- A decoded instance is read off its raw fields.
private theorem raw_of_decode {x : List Bool} {i : StaffSchedulingInstance}
    (h : bitDecode x = some i) :
    ∃ (mR kR nR : List Bool) (cs rr : List (List Bool)),
      x = delimit mR ++ (delimit kR ++ (delimit (frames cs) ++
        (delimit (rr.map delimit).flatten ++ nR))) ∧
      i = (decodeNat mR, decodeNat kR, cs, rr.map decodeNat, decodeNat nR) := by
  obtain ⟨m, k, cs, R, n⟩ := i
  obtain ⟨mR, y, rfl, hm, hy⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨kR, z, rfl, hk, hz⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
  obtain ⟨CR, u, rfl, hC, hu⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hz
  obtain ⟨RR, nR, rfl, hR, hn⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hu
  have hCR : CR = frames cs :=
    eq_encode_of_decode_list (fun _ _ h => eq_encode_of_decode_list eq_encode_of_decode_bool h) hC
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hR
  obtain ⟨rr, hrr, rfl⟩ := Option.map_eq_some_iff.mp hR
  refine ⟨mR, kR, nR, cs, rr, ?_, ?_⟩
  · rw [hCR, ← Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hrr]
  · rw [Option.some.inj ((decode_nat mR).symm.trans hm), Option.some.inj
      ((decode_nat kR).symm.trans hk), Option.some.inj ((decode_nat nR).symm.trans hn)]

/-! ### The SUBSET-SUM check on raw numbers -/

/-- The raw encoding of a list of numbers, a frame for each number in canonical binary. -/
private def encNats (as : List ℕ) : List Bool := ((as.map encodeNat).map delimit).flatten

private theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ encNats as := by
  simp [encodeSS, encNats, List.flatMap_def, List.map_map, Function.comp_def]

private theorem length_le_encNats (as : List ℕ) : as.length ≤ (encNats as).length := by
  have := length_le_length_flatten_delimit (as.map encodeNat)
  simpa [encNats] using this

private theorem encNats_inj {as bs : List ℕ} (h : encNats as = encNats bs) : as = bs := by
  have h1 := congrArg undelimitBlocks h
  rw [encNats, encNats, undelimitBlocks_flatten_delimit, undelimitBlocks_flatten_delimit] at h1
  have hinj : Function.Injective encodeNat := fun a b hab => by
    simpa [Computability.decode_encodeNat] using congrArg decodeNat hab
  exact (List.map_injective_iff.mpr hinj) (Option.some.inj h1)

-- `ssCheck` on a raw target `p` and raw numbers `FL`.
private theorem ssCheck_delimit (p FL mask : List Bool) :
    ssCheck (delimit p ++ FL) mask = true ↔
      ∃ as : List ℕ, FL = encNats as ∧ p = encodeNat (pick as mask).sum := by
  constructor
  · intro h
    unfold ssCheck at h
    cases hd : Cslib.Complexity.Karp.SSVerify.decodeSS (delimit p ++ FL) with
    | none => rw [hd] at h; exact absurd h (by simp)
    | some a =>
      obtain ⟨as, t⟩ := a
      rw [hd] at h
      have he := Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some.mp hd
      rw [encodeSS_eq] at he
      have hu := congrArg undelimit he
      rw [undelimit_delimit, undelimit_delimit] at hu
      obtain ⟨hp, hF⟩ := Prod.mk.inj (Option.some.inj hu)
      refine ⟨as, hF.symm, ?_⟩
      rw [← hp, eq_of_beq h]
  · rintro ⟨as, rfl, rfl⟩
    rw [← encodeSS_eq, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]

private theorem pick_nil_mask : ∀ as : List ℕ, pick as [] = []
  | [] => rfl
  | _ :: as => by simpa [pick] using pick_nil_mask as

private theorem pick_replicate : ∀ (as : List ℕ) (L : ℕ), as.length ≤ L →
    pick as (List.replicate L true) = as
  | [], _, _ => rfl
  | a :: as, L, h => by
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at h; omega⟩
    simp [pick, List.replicate_succ, pick_replicate as L (by simpa using h)]

-- The numbers that a mask of first bits selects, summed as in `StaffSchedulingFeasible`.
private theorem sum_pick_map {α : Type} (g : α → Bool) : ∀ (cs : List α) (fs : List ℕ),
    (pick fs (cs.map g)).sum =
      ∑ i : Fin cs.length, fs.getD i 0 * (if g (cs.get i) then 1 else 0)
  | [], fs => by simp [pick_nil_mask]
  | c :: cs, [] => by simp [pick]
  | c :: cs, a :: fs => by
    have h := sum_pick_map g cs fs
    change (pick (a :: fs) (g c :: cs.map g)).sum = ∑ i : Fin (cs.length + 1),
      (a :: fs).getD i 0 * (if g ((c :: cs).get i) then 1 else 0)
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, Fin.sum_univ_succ]
    simp only [List.headD_cons, List.tail_cons, h, Fin.val_zero, List.getD_cons_zero,
      Fin.val_succ, List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ]
    congr 1
    by_cases hc : g c = true <;> simp [hc]

private theorem sum_getD_le : ∀ (L : ℕ) (fs : List ℕ), ∑ i : Fin L, fs.getD i 0 ≤ fs.sum
  | 0, _ => by simp
  | L + 1, [] => by simp
  | L + 1, a :: fs => by
    rw [Fin.sum_univ_succ]
    have := sum_getD_le L fs
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.sum_cons]
    omega

private theorem headD_drop (c : List Bool) (j : ℕ) : (c.drop j).headD false = c.getD j false := by
  induction c generalizing j with
  | nil => simp
  | cons b c ih => cases j <;> simp

private theorem heads_drop (cs : List (List Bool)) (j : ℕ) :
    heads (frames (cs.map (List.drop j))) = cs.map fun c => c.getD j false := by
  rw [heads_frames, List.map_map]
  congr 1
  funext c
  exact headD_drop c j

private theorem afterFrame_iterate (j : ℕ) : ∀ ps : List (List Bool),
    afterFrame^[j] ((ps.map delimit).flatten) = ((ps.drop j).map delimit).flatten := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro ps
    cases ps with
    | nil => simpa using Function.iterate_fixed afterFrame_nil (j + 1)
    | cons p ps =>
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, afterFrame_delimit, ih]
      rfl

private theorem firstFrame_drop (ps : List (List Bool)) (j : ℕ) (hj : j < ps.length) :
    firstFrame (((ps.drop j).map delimit).flatten) = ps[j] := by
  have h : ps.drop j = ps[j] :: ps.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [h, List.map_cons, List.flatten_cons, firstFrame_delimit]

/-! ### The verifier -/

/-- The verifier on `delimit x ++ w`, for a raw instance `x` and a raw certificate
`w = delimit F ++ (delimit T ++ S)` with the numbers of workers `F`, the coverages `T` and the
total `S`. -/
private def checkT (t : List Bool) : Bool :=
  (bitDecode (α := StaffSchedulingInstance) (fld0 t)).isSome && wfRaw (fld0 t) &&
    ssCheck (delimit (rest3 t) ++ fld1 t) (ones (fld1 t)) &&
    !decide (decodeNat (rest4 (fld0 t)) < decodeNat (rest3 t)) &&
    (fld0 (finP (lay [true] (fld2 (fld0 t)) (fld2 t) (fld3 (fld0 t)) (fld1 t)))).headD false

private theorem polyCheckT : IsPolyTime checkT := by
  have hdec : PolyDecodable StaffSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))
  have hinit : IsPolyTime fun t =>
      lay [true] (fld2 (fld0 t)) (fld2 t) (fld3 (fld0 t)) (fld1 t) :=
    polyPack (polyConst [true]) (polyPack (polyFld0.comp polyFld2)
      (polyPack polyFld2 (polyPack (polyFld0.comp polyFld3) polyFld1)))
  exact polyAnd (polyAnd (polyAnd (polyAnd (hdec _ polyFld0) (polyFld0.comp polyWfRaw))
    (polySsCheck (polyPack polyRest3 polyFld1) (polyFld1.comp (polyScan _ _ _))))
    (polyNotB (polyNatLt (polyFld0.comp polyRest4) polyRest3)))
    (polyHead ((hinit.comp polyFinP).comp polyFld0))

private theorem fields_cert (x F T S : List Bool) :
    fld0 (delimit x ++ (delimit F ++ (delimit T ++ S))) = x ∧
      fld1 (delimit x ++ (delimit F ++ (delimit T ++ S))) = F ∧
      fld2 (delimit x ++ (delimit F ++ (delimit T ++ S))) = T ∧
      rest3 (delimit x ++ (delimit F ++ (delimit T ++ S))) = S := by
  simp [fld0, fld1, fld2, rest3]

/-! ### Soundness -/

/-- Numbers of workers whose total is at most `n` and whose selections by the periods' masks meet
the requirements give a feasible instance. -/
private theorem feasible_of_sums {m k n : ℕ} {cs : List (List Bool)} {R fs : List ℕ}
    (htot : fs.sum ≤ n)
    (hcov : ∀ j < m, R.getD j 0 ≤ (pick fs (cs.map fun c => c.getD j false)).sum) :
    StaffSchedulingFeasible (m, k, cs, R, n) := by
  refine ⟨fun c => fs.getD c 0, (sum_getD_le _ fs).trans htot, fun j hj => ?_⟩
  have h := hcov j hj
  rw [sum_pick_map] at h
  exact h

private theorem checkT_sound {x w : List Bool} (hw : checkT (delimit x ++ w) = true) :
    staffSchedulingDec x = true := by
  have hx : fld0 (delimit x ++ w) = x := by simp [fld0]
  have hF : fld1 (delimit x ++ w) = firstFrame w := by simp [fld1]
  have hT : fld2 (delimit x ++ w) = firstFrame (afterFrame w) := by simp [fld2]
  have hS : rest3 (delimit x ++ w) = afterFrame (afterFrame w) := by simp [rest3]
  simp only [checkT, hx, hF, hT, hS, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at hw
  obtain ⟨⟨⟨⟨hdec, hwf⟩, htot⟩, hle⟩, hfin⟩ := hw
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hdec
  obtain ⟨mR, kR, nR, cs, rr, rfl, rfl⟩ := raw_of_decode hi
  obtain ⟨-, -, h2, h3, h4⟩ := fields_tuple mR kR (frames cs) (rr.map delimit).flatten nR
  rw [h2, h3, finP_frames, verdict_iff] at hfin
  rw [h4] at hle
  have hwf' := (wfRaw_iff mR kR nR cs rr).mp hwf
  obtain ⟨fs, hfs, hS'⟩ := (ssCheck_delimit _ _ _).mp htot
  rw [ones_eq, pick_replicate fs _ (hfs ▸ length_le_encNats fs)] at hS'
  rw [hS', Computability.decode_encodeNat] at hle
  unfold staffSchedulingDec
  rw [hi]
  simp only [decide_eq_true_eq]
  refine ⟨hwf', feasible_of_sums hle fun j hj => ?_⟩
  have hlen : (rr.map decodeNat).length = decodeNat mR := hwf'.2.2.2.2
  have hj' : j < rr.length := by
    rw [List.length_map] at hlen
    omega
  have hp := hfin j hj'
  simp only [periodOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt] at hp
  obtain ⟨fs', hfs', hT'⟩ := (ssCheck_delimit _ _ _).mp hp.1
  rw [hfs] at hfs'
  rw [← encNats_inj hfs', heads_drop] at hT'
  have := hp.2
  rw [hT', Computability.decode_encodeNat] at this
  simpa [List.getD_eq_getElem?_getD, hj'] using this

/-! ### Completeness -/

-- A number at most the value of a raw numeral `p` has a canonical encoding at most one bit longer
-- than `p`.
private theorem length_encodeNat_le {a : ℕ} {p : List Bool} (h : a ≤ decodeNat p) :
    (encodeNat a).length ≤ p.length + 1 := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  calc a.size ≤ (decodeNat p).size := Nat.size_le_size h
    _ = (encodeNat (decodeNat p)).length :=
      (MetaMathlibExt.BinaryNatEncoding.length_encodeNat _).symm
    _ = (Cslib.Complexity.FramedCNF.normalizeNat p).length := by
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    _ ≤ p.length + 1 := Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encNats_le (B : ℕ) : ∀ as : List ℕ,
    (∀ a ∈ as, (encodeNat a).length ≤ B) → (encNats as).length ≤ as.length * (2 * B + 1)
  | [], _ => by simp [encNats]
  | a :: as, h => by
    have h1 := h a (by simp)
    have h2 := length_encNats_le B as (fun b hb => h b (by simp [hb]))
    simp only [encNats, List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons] at h2 ⊢
    rw [Nat.succ_mul]
    linarith

private theorem checkT_complete {x : List Bool} (hx : staffSchedulingDec x = true) :
    ∃ w : List Bool, w.length ≤ 13 * (x.length + 1) ^ 2 ∧ checkT (delimit x ++ w) = true := by
  unfold staffSchedulingDec at hx
  cases hd : bitDecode (α := StaffSchedulingInstance) x with
  | none => rw [hd] at hx; exact absurd hx (by simp)
  | some i =>
    rw [hd] at hx
    simp only [decide_eq_true_eq] at hx
    obtain ⟨mR, kR, nR, cs, rr, rfl, rfl⟩ := raw_of_decode hd
    obtain ⟨hwf, f, hf, hcov⟩ := hx
    have hlen : rr.length = decodeNat mR := by
      have := hwf.2.2.2.2
      rwa [List.length_map] at this
    -- The certificate: the numbers of workers, the coverages and the total.
    let T : ℕ → ℕ := fun j => ∑ c, f c * (if (cs.get c).getD j false then 1 else 0)
    let fs : List ℕ := List.ofFn f
    let Ts : List ℕ := (List.range rr.length).map T
    have hfs_get (c : Fin cs.length) : fs.getD c 0 = f c := by
      simp [fs, List.getD_eq_getElem?_getD]
    have hfs_sum : fs.sum = ∑ c, f c := List.sum_ofFn
    have hT (j : ℕ) : (pick fs (cs.map fun c => c.getD j false)).sum = T j := by
      rw [sum_pick_map]
      exact Finset.sum_congr rfl fun c _ => by rw [hfs_get]
    have hTle (j : ℕ) : T j ≤ ∑ c, f c :=
      Finset.sum_le_sum fun c _ => by split <;> simp
    have hfs_le : ∀ a ∈ fs, a ≤ decodeNat nR := by
      intro a ha
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp ha
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans hf
    have hTs_le : ∀ a ∈ Ts, a ≤ decodeNat nR := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact (hTle j).trans hf
    refine ⟨delimit (encNats fs) ++ (delimit (encNats Ts) ++ encodeNat (∑ c, f c)), ?_, ?_⟩
    · -- The length bound.
      have hx := length_le_length_flatten_delimit (cs.map bitEncode)
      have hr := length_le_length_flatten_delimit rr
      rw [List.length_map] at hx
      have hF := length_encNats_le (nR.length + 1) fs
        (fun a ha => length_encodeNat_le (hfs_le a ha))
      have hTs := length_encNats_le (nR.length + 1) Ts
        (fun a ha => length_encodeNat_le (hTs_le a ha))
      have htot := length_encodeNat_le hf
      have hfsl : fs.length = cs.length := List.length_ofFn
      have hTsl : Ts.length = rr.length := by simp [Ts]
      rw [hfsl] at hF
      rw [hTsl] at hTs
      generalize hL : (delimit mR ++ (delimit kR ++ (delimit (frames cs) ++
        (delimit (rr.map delimit).flatten ++ nR)))).length = L
      have hL' := hL
      simp only [frames, List.length_append, length_delimit] at hL'
      have hcs : cs.length ≤ L := by omega
      have hrr : rr.length ≤ L := by omega
      have hn : nR.length ≤ L := by omega
      have hF' : (encNats fs).length ≤ L * (2 * L + 3) :=
        hF.trans (Nat.mul_le_mul hcs (by omega))
      have hTs' : (encNats Ts).length ≤ L * (2 * L + 3) :=
        hTs.trans (Nat.mul_le_mul hrr (by omega))
      simp only [List.length_append, length_delimit]
      nlinarith
    · -- The verifier accepts.
      obtain ⟨h0, h1, h2, h3⟩ := fields_cert
        (delimit mR ++ (delimit kR ++ (delimit (frames cs) ++
          (delimit (rr.map delimit).flatten ++ nR)))) (encNats fs) (encNats Ts)
          (encodeNat (∑ c, f c))
      obtain ⟨-, -, x2, x3, x4⟩ := fields_tuple mR kR (frames cs) (rr.map delimit).flatten nR
      simp only [checkT, h0, h1, h2, h3, x2, x3, x4, finP_frames, hd, Option.isSome_some,
        Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        Computability.decode_encodeNat]
      refine ⟨⟨⟨(wfRaw_iff mR kR nR cs rr).mpr hwf, ?_⟩, hf⟩, ?_⟩
      · refine (ssCheck_delimit _ _ _).mpr ⟨fs, rfl, ?_⟩
        rw [ones_eq, pick_replicate _ _ (length_le_encNats fs), hfs_sum]
      · refine (verdict_iff rr cs _ _).mpr fun j hj => ?_
        have hTj : firstFrame (afterFrame^[j] (encNats Ts)) = encodeNat (T j) := by
          rw [encNats, afterFrame_iterate, firstFrame_drop _ _ (by simpa [Ts] using hj)]
          simp [Ts]
        rw [hTj]
        simp only [periodOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          not_lt, Computability.decode_encodeNat]
        refine ⟨(ssCheck_delimit _ _ _).mpr ⟨fs, rfl, ?_⟩, ?_⟩
        · rw [heads_drop, hT]
        · have := hcov j (hlen ▸ hj)
          have hg : (rr.map decodeNat).getD j 0 = decodeNat rr[j] := by
            simp [List.getD_eq_getElem?_getD, hj]
          rw [hg] at this
          exact this

/-! ### Membership in NP -/

/-- **STAFF SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem staffScheduling_mem_NP :
    staffSchedulingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 13 * (Polynomial.X + 1) ^ 2, fun q => checkT (delimit q.1 ++ q.2),
    polyToRaw.comp polyCheckT, fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => checkT_sound hw⟩⟩
  obtain ⟨w, hlen, hw⟩ := checkT_complete hx
  exact ⟨w, by simpa using hlen, hw⟩

end MetaMathlibExt.Complexity.NPComplete.StaffScheduling
