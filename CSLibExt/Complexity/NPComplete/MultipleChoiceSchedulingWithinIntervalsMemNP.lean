/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS belongs to NP

A certificate lists, for each task `t` in order, a starting time `s(t)` and a list of Booleans
that marks, among all tasks, those running at time `s(t)`. The check `check i T` asks that the
instance is well formed, that each task starts inside one of its permissible intervals, and that
the marks of each task `j` cover every task `t` with `s(t) ≤ s(j) < s(t) + l` while marking at
most `m` tasks. Checking the starting times suffices: a task running at a time `u` starts no
later than the latest start `s(j)` of a task running at `u` and ends after `u ≥ s(j)`, so it is
running at `s(j)`, and no more tasks run at `u` than at `s(j)` (`card_le_of_starts`). Starting
times are only compared, never enumerated, so the certificate stays short when the intervals are
long.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed instance with feasible starting times `s` passes the certificate of `s`,
  which has at most `10 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. Two private pieces of glue complete those loops: the comparison of a sum of two
  binary naturals with a third (`polyAddLe`), a carry scan that other membership proofs with
  additive constraints need too, and a finite-state scan that keeps the `true` entries of an
  encoded list of Booleans (`trues`).
* `multipleChoiceSchedulingWithinIntervals_mem_NP`: MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS
  belongs to NP.

## Implementation notes

`bitsVal_eq`, `cmp_bit`, `polyBit` and `bitsVal_normalizeNat` are adapted from the private
declarations of the same names in
`CSLibExt/Computability/Complexity/PolynomialEncoding/FrameLoop.lean`, and
`decodeNat_eq_of_decode` and `size_decodeNat_le` from those of
`CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Comparing a sum of two binary naturals with a third

The comparison of `a + b` with `c` reads the three numbers least significant bit first, adds the
bits of `a` and `b` to a carry, and compares each sum bit with the bit of `c`, as the private
comparison step `stepC` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`
compares two numbers. Other membership proofs with additive constraints need the same check; it
stays private here. -/

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- The outcome of comparing `A + B + carry` with `C` when `le` says whether the lower bits read
-- so far are at most those of `C`.
private def sumCmp (A B cr C : ℕ) (le : Bool) : Bool :=
  if A + B + cr = C then le else decide (A + B + cr < C)

private theorem cmp_bit (b z : Bool) (S C : ℕ) (le : Bool) :
    (if S = C then (if (b == z) = true then le else z) else decide (S < C)) =
      (if b.toNat + 2 * S = z.toNat + 2 * C then le
        else decide (b.toNat + 2 * S < z.toNat + 2 * C)) := by
  rcases lt_trichotomy S C with h | h | h
  · have h₁ : b.toNat + 2 * S ≠ z.toNat + 2 * C := by cases b <;> cases z <;> simp <;> omega
    have h₂ : b.toNat + 2 * S < z.toNat + 2 * C := by cases b <;> cases z <;> simp <;> omega
    simp [h, h.ne, h₁, h₂]
  · subst h
    cases b <;> cases z <;> simp
  · have h₁ : b.toNat + 2 * S ≠ z.toNat + 2 * C := by cases b <;> cases z <;> simp <;> omega
    have h₂ : ¬ b.toNat + 2 * S < z.toNat + 2 * C := by cases b <;> cases z <;> simp <;> omega
    simp [h.ne', h₁, h₂, not_lt.mpr h.le]

private theorem sumCmp_bit (x y z cr le : Bool) (A B C : ℕ) :
    sumCmp A B ((x && y) || (cr && (x != y))).toNat C
        (if ((x != y) != cr) == z then le else z) =
      sumCmp (x.toNat + 2 * A) (y.toNat + 2 * B) cr.toNat (z.toNat + 2 * C) le := by
  have hs : x.toNat + 2 * A + (y.toNat + 2 * B) + cr.toNat =
      ((x != y) != cr).toNat + 2 * (A + B + ((x && y) || (cr && (x != y))).toNat) := by
    cases x <;> cases y <;> cases cr <;> simp <;> omega
  unfold sumCmp
  rw [hs]
  exact cmp_bit _ _ _ _ _

private theorem sumCmp_zero (A B C : ℕ) : sumCmp A B 0 C true = decide (A + B ≤ C) := by
  unfold sumCmp
  by_cases h : A + B = C
  · simp [h]
  · simp only [Nat.add_zero, h, ite_false]
    exact decide_eq_decide.mpr (by omega)

-- One step of the adder state `delimit a ++ (delimit b ++ (delimit c ++ [carry, le]))`: the
-- next bits of `a`, `b` and `c` are read, the first two are added to the carry, and the sum bit is
-- compared with the bit of `c`.
private def addStep (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [(a.headD false && b.headD false) || (v.headD false && (a.headD false != b.headD false)),
      if ((a.headD false != b.headD false) != v.headD false) == c.headD false then
        v.tail.headD false
      else c.headD false]))

private theorem addStep_iterate : ∀ (k : ℕ) (a b c : List Bool) (cr le : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      addStep^[k + 1] (delimit a ++ (delimit b ++ (delimit c ++ [cr, le]))) =
        delimit [] ++ (delimit [] ++ (delimit [] ++
          [false, sumCmp (bitsVal a) (bitsVal b) cr.toNat (bitsVal c) le])) := by
  intro k
  induction k with
  | zero =>
    intro a b c cr le ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    cases cr <;> simp [addStep, sumCmp, bitsVal]
  | succ k ih =>
    intro a b c cr le ha hb hc
    rw [Function.iterate_succ_apply]
    have hs : addStep (delimit a ++ (delimit b ++ (delimit c ++ [cr, le]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [(a.headD false && b.headD false) || (cr && (a.headD false != b.headD false)),
            if ((a.headD false != b.headD false) != cr) == c.headD false then le
            else c.headD false])) := by
      simp [addStep]
    rw [hs, ih _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega), bitsVal_eq a,
      bitsVal_eq b, bitsVal_eq c, sumCmp_bit]

private theorem length_addStep (s : List Bool) : (addStep s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [addStep, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

private theorem polyAddStep : IsPolyTime addStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyHead hF
  have hb := polyHead (hA.comp hF)
  have hc := polyHead ((hA.comp hA).comp hF)
  have hv := polyHead ((hA.comp hA).comp hA)
  have hw := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hxy := combine (fun x y => x != y) ha hb
  have hcarry := combine Bool.or (combine Bool.and ha hb) (combine Bool.and hv hxy)
  have hle := polyIteB (combine (fun x y => x == y) (combine (fun x y => x != y) hxy hv) hc) hw hc
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail) (polyAppend (polyBit hcarry) (polyBit hle))))

-- The adder run on `delimit a ++ (delimit b ++ c)`, on the normalized payloads, with no carry and
-- `le` set (empty lower parts are equal).
private def addLeRun (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) ++
        [false, true]))
  afterFrame (afterFrame (afterFrame (addStep^[(bitEncode t).length + 1] t)))

private theorem polyAddLeRun : IsPolyTime addLeRun := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN) (polyConst [false, true])))
  have hiter := IsPolyTime.iterate polyAddStep 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_addStep t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem bitsVal_normalizeNat (p : List Bool) :
    bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem addLeRun_eq (s : List Bool) :
    addLeRun s = [false, decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) ≤
      decodeNat (afterFrame (afterFrame s)))] := by
  simp only [addLeRun]
  rw [addStep_iterate]
  · simp only [afterFrame_delimit, bitsVal_normalizeNat, Bool.toNat_false, sumCmp_zero]
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

-- Comparing the sum of the values of two binary payloads with the value of a third.
private theorem polyAddLe {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) := by
  have h := polyHead ((polyPack ha (polyPack hb hc)).comp (polyAddLeRun.comp polyTail))
  simpa [Function.comp_def, addLeRun_eq] using h

private theorem polyNatLe {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  convert polyNotB (polyNatLt hb ha) using 2 with s
  rw [Bool.eq_iff_iff]
  simp

/-! ### Keeping the `true` entries of a list of Booleans -/

-- One transition of the scan that keeps the frames of the `true` entries of an encoded list of
-- Booleans: `none` before a frame, `some none` before its bit and `some (some b)` before its end.
private def truesStep : Option (Option Bool) → Bool → Option (Option Bool) × List Bool
  | none, _ => (some none, [])
  | some none, b => (some (some b), [])
  | some (some b), _ => (none, if b then [true, true, false] else [])

-- The frames of the `true` entries of an encoded list of Booleans.
private def trues : List Bool → List Bool := scan truesStep (fun _ => []) none

private theorem polyTrues : IsPolyTime trues := polyScan _ _ _

private theorem trues_encode (bs : List Bool) :
    trues (bitEncode bs) = bitEncode (bs.filter id) := by
  simp only [trues, Cslib.Complexity.DenseSAT.Converter.bitEncode_list]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simpa [Cslib.Complexity.DenseSAT.Converter.encSnd, scan, truesStep] using ih

private theorem eq_bitEncode_of_decode {p bs : List Bool}
    (h : bitDecode (α := List Bool) p = some bs) : p = bitEncode bs := by
  change (undelimitBlocks p).bind (List.mapM bitDecode) = some bs at h
  obtain ⟨blocks, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  change _ = ((bs.map bitEncode).map delimit).flatten
  congr 2
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih => rw [bool_eq_of_decode hba, ih]; rfl

private theorem frameLt_trues {p bs : List Bool} (h : bitDecode (α := List Bool) p = some bs)
    (j : List Bool) : frameLt j (trues p) = decide (decodeNat j < bs.count true) := by
  rw [eq_bitEncode_of_decode h, trues_encode, frameLt_decode (bitDecode_bitEncode _) j,
    List.count_eq_length_filter]
  congr 3

/-! ### Counting tasks -/

private theorem card_filter_getElem {n : ℕ} (B : List Bool) (hB : B.length = n) :
    (Finset.univ.filter fun t : Fin n => B[t.1]'(hB ▸ t.2) = true).card = B.count true := by
  subst hB
  have h := (List.nodup_finRange B.length).card_eq_countP (P := fun t => B[t.1] = true)
  rw [List.toFinset_finRange] at h
  rw [h]
  conv_rhs => rw [← List.map_getElem_finRange B]
  rw [List.count, List.countP_map]
  congr 1

-- At most as many tasks run at any time `u` as at the latest start of a task running at `u`.
private theorem card_le_of_starts {n l m : ℕ} (s : Fin n → ℕ)
    (h : ∀ j, (Finset.univ.filter fun t => s t ≤ s j ∧ s j < s t + l).card ≤ m) (u : ℕ) :
    (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + l).card ≤ m := by
  rcases (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + l).eq_empty_or_nonempty with hR | hR
  · rw [hR]
    exact Nat.zero_le _
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ s hR
    refine le_trans (Finset.card_le_card fun t ht => ?_) (h j)
    have hjt := hmax t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ht ⊢
    omega

/-! ### The check on decoded instances -/

/-- The certificate: for each task, in order, its starting time `s` and the list of Booleans that
marks the tasks running at time `s`. -/
private abbrev Certificate := List (ℕ × List Bool)

-- A task with starting time `s'` runs at time `s`: `s' ≤ s < s' + l`.
private def runsAt (l s' s : ℕ) : Bool := decide (s' ≤ s) && !decide (s' + l ≤ s)

private theorem runsAt_eq_true {l s' s : ℕ} : runsAt l s' s = true ↔ s' ≤ s ∧ s < s' + l := by
  simp only [runsAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

-- Every permissible interval `(a, b)` has `a + l ≤ b`.
private def wellFormedB (i : MultipleChoiceSchedulingWithinIntervalsInstance) : Bool :=
  i.2.2.all fun C => C.all fun I => decide (I.1 + i.2.1 ≤ I.2)

-- A task of length `l` with permissible intervals `C` that starts at `s` starts inside one of them.
private def placed (l : ℕ) (C : List (ℕ × ℕ)) (s : ℕ) : Bool :=
  C.any fun I => decide (I.1 ≤ s) && decide (s + l ≤ I.2)

-- The marks `e.2` of a certificate entry `e` cover every task of `T` running at time `e.1` and
-- mark at most `m` tasks.
private def capOk (m l : ℕ) (T : Certificate) (e : ℕ × List Bool) : Bool :=
  !decide (m < e.2.count true) &&
    (decide (e.2.length = T.length) && (e.2.zip T).all fun q => q.1 || !runsAt l q.2.1 e.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MultipleChoiceSchedulingWithinIntervalsInstance) (T : Certificate) : Bool :=
  wellFormedB i &&
    (decide (i.2.2.length = T.length) && (i.2.2.zip T).all fun p => placed i.2.1 p.1 p.2.1) &&
      T.all (capOk i.1 i.2.1 T)

private theorem getElem_zip_mem {α β : Type} {xs : List α} {ys : List β} {k : ℕ}
    (hx : k < xs.length) (hy : k < ys.length) : (xs[k], ys[k]) ∈ xs.zip ys := by
  have hk : k < (xs.zip ys).length := by simp [hx, hy]
  have := List.getElem_mem hk
  rwa [List.getElem_zip] at this

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MultipleChoiceSchedulingWithinIntervalsInstance}
    {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ MultipleChoiceSchedulingWithinIntervalsFeasible i := by
  obtain ⟨m, l, C⟩ := i
  simp only [check, wellFormedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hwf, hlen, hplace⟩, hcap⟩ := h
  have hT (t : Fin C.length) : t.1 < T.length := lt_of_lt_of_eq t.2 hlen
  refine ⟨hwf, fun t => (T[t.1]'(hT t)).1, card_le_of_starts _ fun j => ?_, fun t => ?_⟩
  · have he := hcap _ (List.getElem_mem (hT j))
    simp only [capOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true] at he
    obtain ⟨hcount, hBlen, hmarks⟩ := he
    have hB : (T[j.1]'(hT j)).2.length = C.length := hBlen.trans hlen.symm
    rw [← card_filter_getElem _ hB] at hcount
    refine le_trans (Finset.card_le_card fun t ht => ?_) hcount
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hq := hmarks _ (getElem_zip_mem (lt_of_lt_of_eq t.2 hB.symm) (hT t))
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hq
    rcases hq with hq | hq
    · exact hq
    · rw [← Bool.not_eq_true, runsAt_eq_true] at hq
      exact absurd ht hq
  · have hp := hplace _ (getElem_zip_mem t.2 (hT t))
    simp only [placed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp

-- The certificate of starting times `s`: each task's starting time and the marks of the tasks
-- running at it.
private def certificateOf (l : ℕ) {n : ℕ} (s : Fin n → ℕ) : Certificate :=
  List.ofFn fun j => (s j, List.ofFn fun t => runsAt l (s t) (s j))

/-- **Completeness.** A well-formed instance with feasible starting times `s` passes the
certificate of `s`. -/
private theorem check_complete {i : MultipleChoiceSchedulingWithinIntervalsInstance}
    (hw : WellFormed i) {s : Fin i.2.2.length → ℕ}
    (hcap : ∀ u : ℕ, (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + i.2.1).card ≤ i.1)
    (hplace : ∀ t : Fin i.2.2.length, ∃ I ∈ i.2.2[t], I.1 ≤ s t ∧ s t + i.2.1 ≤ I.2) :
    check i (certificateOf i.2.1 s) = true := by
  obtain ⟨m, l, C⟩ := i
  simp only [check, wellFormedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hw, by simp [certificateOf], fun p hp => ?_⟩, fun e he => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hkC : k < C.length := by simp at hk; omega
    obtain ⟨I, hI, h₁, h₂⟩ := hplace ⟨k, hkC⟩
    simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, placed, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨I, hI, h₁, h₂⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hB : (List.ofFn fun t => runsAt l (s t) (s j)).length = C.length := List.length_ofFn
    simp only [capOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, by simp [certificateOf], fun q hq => ?_⟩
    · rw [← card_filter_getElem _ hB]
      refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun t _ => ?_)))
        (hcap (s j))
      simp only [List.getElem_ofFn, runsAt_eq_true]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, Bool.or_not_self]

/-! ### The check on raw bit strings -/

-- An interval `I`, read on `delimit l ++ I`.
private def intervalOkRaw (L I : List Bool) : Bool :=
  decide (decodeNat (firstFrame I) + decodeNat L ≤ decodeNat (afterFrame I))

-- The permissible intervals `C` of a task, read on `delimit l ++ C`.
private def taskOkRaw (L C : List Bool) : Bool :=
  allF intervalOkRaw L C

-- An interval `I` holding a task of length `l` that starts at `s`, read on
-- `delimit (delimit l ++ s) ++ I`.
private def holdsRaw (c I : List Bool) : Bool :=
  decide (decodeNat (firstFrame I) ≤ decodeNat (afterFrame c)) &&
    decide (decodeNat (afterFrame c) + decodeNat (firstFrame c) ≤ decodeNat (afterFrame I))

-- The permissible intervals `C` of a task and its certificate entry `e`, read on
-- `delimit l ++ delimit C ++ e`.
private def placedRaw (L C e : List Bool) : Bool :=
  anyF holdsRaw (delimit L ++ firstFrame e) C

-- The mark `b` of the task with certificate entry `e'`, read on
-- `delimit (delimit l ++ s) ++ delimit b ++ e'`.
private def markRaw (c b e' : List Bool) : Bool :=
  b.headD false ||
    !(decide (decodeNat (firstFrame e') ≤ decodeNat (afterFrame c)) &&
      !decide (decodeNat (firstFrame e') + decodeNat (firstFrame c) ≤ decodeNat (afterFrame c)))

-- A certificate entry `e`, read on `delimit (delimit m ++ (delimit l ++ T)) ++ e`.
private def capRaw (c e : List Bool) : Bool :=
  !frameLt (firstFrame c) (trues (afterFrame e)) &&
    all2 markRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame e) (afterFrame e)
      (afterFrame (afterFrame c))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF taskOkRaw (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) &&
    all2 placedRaw (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) w &&
      allF capRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ w)) w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MultipleChoiceSchedulingWithinIntervalsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem taskOkRaw_eq (L C : List Bool) {Ct : List (ℕ × ℕ)} (hC : bitDecode C = some Ct) :
    taskOkRaw L C = Ct.all fun I => decide (I.1 + decodeNat L ≤ I.2) := by
  simp only [taskOkRaw]
  rw [allF_decode hC]
  intro I iv hI
  obtain ⟨ha, hb⟩ := decode_pair_fields hI
  simp only [intervalOkRaw, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb]

private theorem placedRaw_eq (L C e : List Bool) {Ct : List (ℕ × ℕ)} {en : ℕ × List Bool}
    (hC : bitDecode C = some Ct) (he : bitDecode e = some en) :
    placedRaw L C e = placed (decodeNat L) Ct en.1 := by
  obtain ⟨hs, -⟩ := decode_pair_fields he
  simp only [placedRaw, placed]
  rw [anyF_decode hC]
  intro I iv hI
  obtain ⟨ha, hb⟩ := decode_pair_fields hI
  simp only [holdsRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode ha,
    decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hs]

private theorem markRaw_eq (L S b e' : List Bool) {v : Bool} {en : ℕ × List Bool}
    (hb : bitDecode b = some v) (he : bitDecode e' = some en) :
    markRaw (delimit L ++ S) b e' = (v || !runsAt (decodeNat L) en.1 (decodeNat S)) := by
  obtain ⟨hs, -⟩ := decode_pair_fields he
  simp only [markRaw, firstFrame_delimit, afterFrame_delimit, bool_eq_of_decode hb,
    List.headD_cons, decodeNat_eq_of_decode hs, runsAt]

private theorem capRaw_eq (M L w e : List Bool) {T : Certificate} {en : ℕ × List Bool}
    (hw : bitDecode w = some T) (he : bitDecode e = some en) :
    capRaw (delimit M ++ (delimit L ++ w)) e = capOk (decodeNat M) (decodeNat L) T en := by
  obtain ⟨s, B⟩ := en
  obtain ⟨hs, hB⟩ := decode_pair_fields he
  simp only [capRaw, capOk, firstFrame_delimit, afterFrame_delimit, frameLt_trues hB]
  rw [all2_decode hB hw fun b e' v en hb he' => markRaw_eq L _ b e' hb he',
    decodeNat_eq_of_decode hs]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MultipleChoiceSchedulingWithinIntervalsInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨m, l, C⟩ := i
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hL, hC⟩ := decode_pair_fields hx₁
  have em := decodeNat_eq_of_decode hM
  have el := decodeNat_eq_of_decode hL
  simp only [checkRaw, check, wellFormedB]
  rw [allF_decode hC (fun c Ct hc => taskOkRaw_eq _ c hc),
    all2_decode hC hw (fun c e Ct en hc he => placedRaw_eq _ c e hc he),
    allF_decode hw (fun e en he => capRaw_eq _ _ w e hw he), em, el]

private theorem verify_of_decode {x w : List Bool}
    {i : MultipleChoiceSchedulingWithinIntervalsInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MultipleChoiceSchedulingWithinIntervalsInstance) x = none)
    (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInterval : IsPolyTime fun s => intervalOkRaw (firstFrame s) (afterFrame s) :=
    polyAddLe (hA.comp hF) hF (hA.comp hA)
  have hTask : IsPolyTime fun s => taskOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hInterval hF hA
  have hHolds : IsPolyTime fun s => holdsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLe (hA.comp hF) (hF.comp hA))
      (polyAddLe (hF.comp hA) (hF.comp hF) (hA.comp hA))
  have hPlaced : IsPolyTime fun s => placedRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hHolds (polyPack hF ((hA.comp hA).comp hF)) (hA.comp hF)
  have hMark : IsPolyTime fun s => markRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyHead (hA.comp hF))
      (polyNotB (combine Bool.and (polyNatLe ((hA.comp hA).comp hF) (hF.comp hA))
        (polyNotB (polyAddLe ((hA.comp hA).comp hF) (hF.comp hF) (hF.comp hA)))))
  have hCap : IsPolyTime fun s => capRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFrameLt (hF.comp hF) ((hA.comp hA).comp polyTrues)))
      (polyAll2 hMark (polyPack ((hF.comp hA).comp hF) (hA.comp hF)) (hA.comp hA)
        ((hF.comp hA).comp hA))
  have hM := hX.comp hF
  have hL := (hX.comp hA).comp hF
  have hCs := (hX.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (polyAllF hTask hL hCs) (polyAll2 hPlaced hL hCs hW))
    (polyAllF hCap (polyPack hM (polyPack hL hW)) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MultipleChoiceSchedulingWithinIntervalsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_bool))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Every right endpoint of a decoded list of interval lists is at most one bit longer than the bit
-- string it is decoded from.
private theorem size_snd_le {x : List Bool} {C : List (List (ℕ × ℕ))}
    (hx : bitDecode x = some C) {Ct : List (ℕ × ℕ)} (hCt : Ct ∈ C) {I : ℕ × ℕ} (hI : I ∈ Ct) :
    I.2.size ≤ x.length + 1 := by
  have h₁ : ∀ (b : List Bool) (J : ℕ × ℕ), bitDecode b = some J → J.2.size - 1 ≤ b.length := by
    intro b J hb
    obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    have := size_decodeNat_le r
    rw [decodeNat_eq_of_decode hr] at this
    simp only [List.length_append, length_delimit]
    omega
  have h₂ : ∀ (b : List Bool) (D : List (ℕ × ℕ)), bitDecode b = some D →
      (D.map fun J => J.2.size - 1).sum ≤ b.length :=
    fun b D hb => sum_le_of_decode _ h₁ hb
  have h₃ := sum_le_of_decode _ h₂ hx
  have h₄ : I.2.size - 1 ≤ (Ct.map fun J => J.2.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hI)
  have h₅ : (Ct.map fun J => J.2.size - 1).sum ≤
      (C.map fun D => (D.map fun J => J.2.size - 1).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun D => (D.map fun J => J.2.size - 1).sum) hCt)
  omega

private theorem length_encode_certificate_le (T : Certificate) (a n : ℕ)
    (h : ∀ e ∈ T, e.1.size ≤ a ∧ e.2.length ≤ n) :
    (bitEncode T).length ≤ T.length * (4 * a + 6 * n + 3) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e T ih =>
    have he := h e (by simp)
    have hT := ih fun e' he' => h e' (by simp [he'])
    change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** The certificate of starting times that place every task inside
one of its permissible intervals is at most `10 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : MultipleChoiceSchedulingWithinIntervalsInstance} (hx : bitDecode x = some i)
    {s : Fin i.2.2.length → ℕ}
    (hplace : ∀ t : Fin i.2.2.length, ∃ I ∈ i.2.2[t], I.1 ≤ s t ∧ s t + i.2.1 ≤ I.2) :
    (bitEncode (certificateOf i.2.1 s)).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨m, l, C⟩ := i
  obtain ⟨Mp, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Lp, Cp, rfl, -, hC⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have hn : C.length ≤ Cp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hC
  have hsize : ∀ e ∈ certificateOf l s, e.1.size ≤ Cp.length + 1 ∧ e.2.length ≤ C.length := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨I, hI, -, hle⟩ := hplace j
    exact ⟨(Nat.size_le_size (by omega : s j ≤ I.2)).trans
      (size_snd_le hC (List.getElem_mem _) hI), by simp⟩
  have h := length_encode_certificate_le _ _ _ hsize
  have hlen : (certificateOf l s).length = C.length := List.length_ofFn
  rw [hlen] at h
  simp only [List.length_append, length_delimit]
  have h₁ : C.length * (4 * (Cp.length + 1) + 6 * C.length + 3) ≤
      (2 * Mp.length + 1 + (2 * Lp.length + 1 + Cp.length)) *
        (10 * (2 * Mp.length + 1 + (2 * Lp.length + 1 + Cp.length)) + 7) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multipleChoiceSchedulingWithinIntervals_mem_NP :
    multipleChoiceSchedulingWithinIntervalsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultipleChoiceSchedulingWithinIntervalsInstance) x with
  | none =>
    simp [multipleChoiceSchedulingWithinIntervalsDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [multipleChoiceSchedulingWithinIntervalsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hcap, hplace⟩
      refine ⟨bitEncode (certificateOf i.2.1 s), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hplace
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hcap hplace
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
