/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Streams
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
public import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# Reading an instance and a certificate

The checks that an instance and a certificate are well framed, and that the lengths and the weight
bound agree, as polynomial-time functions of the bit strings.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.Fueled
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

/-- Two raw maps on the same input can be paired. -/
theorem polyPair' {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

theorem rep_ofBool {b : List Bool → Bool} (hb : IsPolyTime b) :
    Rep (fun r : RawBits => b r.bits) :=
  ⟨fun s => [b s], hb.comp isPolyTime_singleton, fun r => by simp [bitEncode_bool]; rfl⟩

theorem rep_ofRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    Rep (fun r : RawBits => (⟨f r.bits⟩ : RawBits)) :=
  ⟨f, hf, fun _ => rfl⟩

/-- The instance and certificate of a pair `(x, w)` encoded as `delimit x ++ w`. -/
def xOf (s : List Bool) : List Bool := field true false s
def wOf (s : List Bool) : List Bool := field false true s

def pOf (x : List Bool) : List Bool := field true false x
def wsrOf (x : List Bool) : List Bool := field false true x
def mOf (x : List Bool) : List Bool := field true false (pOf x)
def r1Of (x : List Bool) : List Bool := field false true (pOf x)
def rrOf (x : List Bool) : List Bool := field true false (r1Of x)
def kbOf (x : List Bool) : List Bool := field false true (r1Of x)

def lhOf (w : List Bool) : List Bool := field true false w
def w1Of (w : List Bool) : List Bool := field false true w
def slOf (w : List Bool) : List Bool := field true false (w1Of w)
def fuOf (w : List Bool) : List Bool := field false true (w1Of w)

theorem poly_pOf : IsPolyTime pOf := polyField true false
theorem poly_wsrOf : IsPolyTime wsrOf := polyField false true
theorem poly_mOf : IsPolyTime mOf := (polyField true false).comp (polyField true false)
theorem poly_r1Of : IsPolyTime r1Of := (polyField true false).comp (polyField false true)
theorem poly_rrOf : IsPolyTime rrOf := poly_r1Of.comp (polyField true false)
theorem poly_kbOf : IsPolyTime kbOf := poly_r1Of.comp (polyField false true)
theorem poly_lhOf : IsPolyTime lhOf := polyField true false
theorem poly_w1Of : IsPolyTime w1Of := polyField false true
theorem poly_slOf : IsPolyTime slOf := poly_w1Of.comp (polyField true false)
theorem poly_fuOf : IsPolyTime fuOf := poly_w1Of.comp (polyField false true)

/-- The raw form of an instance: the numeral of `m`, the rows, the numeral of `K` and the
weights. -/
def xEnc (M RR KB : List Bool) (qs : List (List Bool)) : List Bool :=
  delimit (delimit M ++ (delimit RR ++ KB)) ++ frames qs

/-- The raw form of a certificate: the alternating mask and phasing, the numeral of the slack and
the padding. -/
def wEnc (LH SL FU : List Bool) : List Bool := delimit LH ++ (delimit SL ++ FU)

@[simp] theorem pOf_xEnc (M RR KB qs) : pOf (xEnc M RR KB qs) = delimit M ++ (delimit RR ++ KB) :=
    by
  simp [pOf, xEnc, field_delimit]
@[simp] theorem wsrOf_xEnc (M RR KB qs) : wsrOf (xEnc M RR KB qs) = frames qs := by
  simp [wsrOf, xEnc, field_delimit]
@[simp] theorem mOf_xEnc (M RR KB qs) : mOf (xEnc M RR KB qs) = M := by
  simp [mOf, field_delimit]
@[simp] theorem r1Of_xEnc (M RR KB qs) : r1Of (xEnc M RR KB qs) = delimit RR ++ KB := by
  simp [r1Of, field_delimit]
@[simp] theorem rrOf_xEnc (M RR KB qs) : rrOf (xEnc M RR KB qs) = RR := by
  simp [rrOf, field_delimit]
@[simp] theorem kbOf_xEnc (M RR KB qs) : kbOf (xEnc M RR KB qs) = KB := by
  simp [kbOf, field_delimit]
@[simp] theorem lhOf_wEnc (LH SL FU) : lhOf (wEnc LH SL FU) = LH := by
  simp [lhOf, wEnc, field_delimit]
@[simp] theorem w1Of_wEnc (LH SL FU) : w1Of (wEnc LH SL FU) = delimit SL ++ FU := by
  simp [w1Of, wEnc, field_delimit]
@[simp] theorem slOf_wEnc (LH SL FU) : slOf (wEnc LH SL FU) = SL := by
  simp [slOf, field_delimit]
@[simp] theorem fuOf_wEnc (LH SL FU) : fuOf (wEnc LH SL FU) = FU := by
  simp [fuOf, field_delimit]
@[simp] theorem xOf_pair (x w : List Bool) : xOf (delimit x ++ w) = x := by
  simp [xOf, field_delimit]
@[simp] theorem wOf_pair (x w : List Bool) : wOf (delimit x ++ w) = w := by
  simp [wOf, field_delimit]

/-- The instance is a well framed instance. -/
def vx (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (pOf x)).isSome && (undelimit (r1Of x)).isSome &&
    (undelimitBlocks (wsrOf x)).isSome

theorem poly_vx : IsPolyTime vx :=
  ((polyUndelimitIsSome.combine Bool.and (poly_pOf.comp polyUndelimitIsSome)).combine Bool.and
    (poly_r1Of.comp polyUndelimitIsSome)).combine Bool.and
    (poly_wsrOf.comp polyUndelimitBlocksIsSome)

theorem vx_iff (x : List Bool) :
    vx x = true ↔ ∃ M RR KB qs, x = xEnc M RR KB qs := by
  constructor
  · intro h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := (show ((_ ∧ _) ∧ _) ∧ _ by simpa [vx] using h)
    obtain ⟨⟨P, W⟩, hp⟩ := Option.isSome_iff_exists.mp ha
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp
    subst hx
    simp only [pOf, wsrOf, field_delimit, ite_true, ite_false, List.append_nil,
      List.nil_append, Bool.false_eq_true] at hb hc hd
    obtain ⟨⟨M, R1⟩, hm⟩ := Option.isSome_iff_exists.mp hb
    have hP := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hm
    subst hP
    simp only [r1Of, pOf, field_delimit, ite_true, ite_false, List.append_nil, List.nil_append,
      Bool.false_eq_true] at hc
    obtain ⟨⟨RR, KB⟩, hk⟩ := Option.isSome_iff_exists.mp hc
    have hR := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hk
    subst hR
    obtain ⟨qs, hq⟩ := Option.isSome_iff_exists.mp hd
    have hW := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hq
    exact ⟨M, RR, KB, qs, by simp [xEnc, frames, hW]⟩
  · rintro ⟨M, RR, KB, qs, rfl⟩
    simp [vx, xEnc, frames, undelimit_delimit, undelimitBlocks_flatten_delimit, field_delimit,
      pOf, r1Of, wsrOf]

/-- The certificate is a well framed certificate. -/
def vw (w : List Bool) : Bool := (undelimit w).isSome && (undelimit (w1Of w)).isSome

theorem poly_vw : IsPolyTime vw :=
  polyUndelimitIsSome.combine Bool.and (poly_w1Of.comp polyUndelimitIsSome)

theorem vw_iff (w : List Bool) : vw w = true ↔ ∃ LH SL FU, w = wEnc LH SL FU := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := (show _ ∧ _ by simpa [vw] using h)
    obtain ⟨⟨L, W⟩, hp⟩ := Option.isSome_iff_exists.mp ha
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp
    subst hx
    simp only [w1Of, field_delimit, ite_true, ite_false, List.nil_append,
      Bool.false_eq_true] at hb
    obtain ⟨⟨SL, FU⟩, hk⟩ := Option.isSome_iff_exists.mp hb
    have hR := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hk
    subst hR
    exact ⟨L, SL, FU, rfl⟩
  · rintro ⟨LH, SL, FU, rfl⟩
    simp [vw, wEnc, undelimit_delimit, field_delimit, w1Of]

/-! ### The counting checks -/

/-- Canonical re-encoding of the numerals of a framed list, in one pass. -/
def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b])
    (fun last => if last = some false then [true, true, false] else [false])

theorem normList_frames (ps : List (List Bool)) :
    normList (frames ps) = bitEncode (ps.map Computability.decodeNat) := by
  rw [Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  induction ps with
  | nil => simp [normList, frames]
  | cons p ps ih =>
    simp only [frames, List.map_cons, List.flatten_cons] at ih ⊢
    unfold normList at ih ⊢
    rw [blocks_frame, ih, Cslib.Complexity.DenseSAT.Converter.delimit_eq,
        Cslib.Complexity.FramedCNF.normalizeNat]
    cases h : p.getLast? with
    | none => simp
    | some b => cases b <;> simp [List.append_assoc]

theorem pick_replicate_true (n : ℕ) : ∀ k, n ≤ k →
    pick (List.replicate n 1) (List.replicate k true) = List.replicate n 1 := by
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [pick, List.replicate_succ, ih k (by omega)]

theorem pick_append_true (a : ℕ) : ∀ (as : List ℕ) (L : List Bool), L.length = as.length →
    pick (as ++ [a]) (L ++ [true]) = pick as L ++ [a]
  | [], L, h => by
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [pick]
  | b :: as, [], h => by simp at h
  | b :: as, x :: L, h => by
    have := pick_append_true a as L (by simpa using h)
    cases x <;> simp [pick, this]

theorem encodeNat_one : Computability.encodeNat 1 = [true] := rfl

theorem flatMap_replicate_one (n : ℕ) :
    (List.replicate n 1).flatMap (fun a => delimit (Computability.encodeNat a)) =
      (List.replicate n [true, true, false]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, encodeNat_one, delimit]

/-- The counting test: `n` ones are summed to the number of `M`. -/
theorem count_iff (M : List Bool) (n k : ℕ) (hk : n ≤ k) :
    ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat M) ++
      (List.replicate n [true, true, false]).flatten) (List.replicate k true) = true ↔
      n = Computability.decodeNat M := by
  have he : Cslib.Complexity.Karp.encodeSS (List.replicate n 1) (Computability.decodeNat M) =
      delimit (Cslib.Complexity.FramedCNF.normalizeNat M) ++
        (List.replicate n [true, true, false]).flatten := by
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    simp only [Cslib.Complexity.Karp.encodeSS, flatMap_replicate_one]
  rw [← he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, pick_replicate_true n k hk]
  simp

/-- The count of weights equals the number of SNPs. -/
def cnt1 (x : List Bool) : Bool :=
  ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat (mOf x)) ++
      marks [true, true, false] (wsrOf x)) (allTrue (marks [true, true, false] (wsrOf x)))

/-- The count of phasing pairs equals the number of SNPs. -/
def cnt2 (x w : List Bool) : Bool :=
  ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat (mOf x)) ++ pairMarks (lhOf w))
    (allTrue (pairMarks (lhOf w)))

/-- The weight of the removed SNPs, with the slack, is the bound. -/
def cnt3 (x w : List Bool) : Bool :=
  ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat (kbOf x)) ++ normList (wsrOf x) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat (slOf w))) (evenBits (lhOf w) ++ [true])

/-- The alternating string has even length. -/
def evOK (w : List Bool) : Bool := (evenFlag (lhOf w)).headD false

theorem cnt1_iff (M RR KB : List Bool) (qs : List (List Bool)) :
    cnt1 (xEnc M RR KB qs) = true ↔ qs.length = Computability.decodeNat M := by
  simp only [cnt1, mOf_xEnc, wsrOf_xEnc, frames]
  rw [marks_frames, allTrue_spec]
  apply count_iff
  simp
  omega

theorem cnt2_iff (M RR KB : List Bool) (qs : List (List Bool)) (L h : List Bool)
    (SL FU : List Bool) :
    cnt2 (xEnc M RR KB qs) (wEnc (interleave L h) SL FU) = true ↔
      (List.zip L h).length = Computability.decodeNat M := by
  simp only [cnt2, mOf_xEnc, lhOf_wEnc]
  rw [pairMarks_interleave, allTrue_spec]
  apply count_iff
  simp
  omega

theorem evOK_interleave (L h SL FU : List Bool) : evOK (wEnc (interleave L h) SL FU) = true := by
  have : (interleave L h).length % 2 = 0 := by
    simp [interleave, List.length_flatMap]
  simp [evOK, lhOf_wEnc, evenFlag_spec, this]

theorem bitEncode_nat_list (ws : List ℕ) :
    bitEncode ws = ws.flatMap (fun n => delimit (Computability.encodeNat n)) := by
  change ((ws.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

theorem cnt3_iff (M RR KB : List Bool) (qs : List (List Bool)) (L h SL FU : List Bool)
    (hL : L.length = h.length) (hq : L.length = qs.length) :
    cnt3 (xEnc M RR KB qs) (wEnc (interleave L h) SL FU) = true ↔
      (pick (qs.map Computability.decodeNat) L).sum + Computability.decodeNat SL =
        Computability.decodeNat KB := by
  simp only [cnt3, kbOf_xEnc, wsrOf_xEnc, lhOf_wEnc, slOf_wEnc, evenBits_interleave L h hL,
    normList_frames]
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat KB) ++
      bitEncode (qs.map Computability.decodeNat) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat SL) =
      Cslib.Complexity.Karp.encodeSS (qs.map Computability.decodeNat ++ [Computability.decodeNat
          SL])
        (Computability.decodeNat KB) := by
    simp only [Cslib.Complexity.Karp.encodeSS,
        Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      bitEncode_nat_list, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  rw [he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    pick_append_true _ _ _ (by simpa using hq)]
  simp

/-- All checks on the instance and certificate. -/
def okF (s : List Bool) : Bool :=
  vx (xOf s) && vw (wOf s) && evOK (wOf s) && cnt1 (xOf s) && cnt2 (xOf s) (wOf s) &&
    cnt3 (xOf s) (wOf s)

theorem okF_iff (x w : List Bool) :
    okF (delimit x ++ w) = true ↔
      ∃ (M RR KB : List Bool) (qs : List (List Bool)) (L h SL FU : List Bool),
        x = xEnc M RR KB qs ∧ w = wEnc (interleave L h) SL FU ∧ L.length = h.length ∧
          qs.length = Computability.decodeNat M ∧ L.length = Computability.decodeNat M ∧
          (pick (qs.map Computability.decodeNat) L).sum + Computability.decodeNat SL =
            Computability.decodeNat KB := by
  simp only [okF, xOf_pair, wOf_pair, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hx, hw⟩, hev⟩, h1⟩, h2⟩, h3⟩
    obtain ⟨M, RR, KB, qs, rfl⟩ := (vx_iff x).mp hx
    obtain ⟨LH, SL, FU, rfl⟩ := (vw_iff w).mp hw
    have hev' : LH.length % 2 = 0 := by
      simpa [evOK, evenFlag_spec] using hev
    obtain ⟨L, h, hl, rfl⟩ := exists_interleave LH hev'
    have e1 := (cnt1_iff M RR KB qs).mp h1
    have e2 := (cnt2_iff M RR KB qs L h SL FU).mp h2
    simp only [List.length_zip, hl, min_self] at e2
    have e3 := (cnt3_iff M RR KB qs L h SL FU hl (by omega)).mp h3
    exact ⟨M, RR, KB, qs, L, h, SL, FU, rfl, rfl, hl, e1, by omega, e3⟩
  · rintro ⟨M, RR, KB, qs, L, h, SL, FU, rfl, rfl, hl, e1, e2, e3⟩
    refine ⟨⟨⟨⟨⟨(vx_iff _).mpr ⟨M, RR, KB, qs, rfl⟩, (vw_iff _).mpr ⟨_, SL, FU, rfl⟩⟩,
      evOK_interleave L h SL FU⟩, (cnt1_iff M RR KB qs).mpr e1⟩, ?_⟩, ?_⟩
    · apply (cnt2_iff M RR KB qs L h SL FU).mpr
      simp only [List.length_zip]
      omega
    · exact (cnt3_iff M RR KB qs L h SL FU hl (by omega)).mpr e3

theorem poly_xOf : IsPolyTime xOf := polyField true false
theorem poly_wOf : IsPolyTime wOf := polyField false true

theorem poly_evOK : IsPolyTime evOK := by
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  exact poly_lhOf.comp ((polyScan _ _ _).comp head)

theorem poly_cnt1 : IsPolyTime cnt1 := by
  have hI : IsPolyTime (fun x => delimit (Cslib.Complexity.FramedCNF.normalizeNat (mOf x)) ++
      marks [true, true, false] (wsrOf x)) :=
    polyAppend (poly_mOf.comp
        (Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp
      polyDelimit)) (poly_wsrOf.comp (polyBlocks _ _ _))
  have hB : IsPolyTime (fun x => allTrue (marks [true, true, false] (wsrOf x))) :=
    (poly_wsrOf.comp (polyBlocks _ _ _)).comp (polyScan _ _ _)
  exact (polyPair' hI hB).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

theorem poly_cnt2s : IsPolyTime (fun s => cnt2 (xOf s) (wOf s)) := by
  have hI : IsPolyTime (fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (mOf (xOf s))) ++
      pairMarks (lhOf (wOf s))) :=
    polyAppend (poly_xOf.comp (poly_mOf.comp
      (Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit)))
      (poly_wOf.comp (poly_lhOf.comp (polyScan _ _ _)))
  have hB : IsPolyTime (fun s => allTrue (pairMarks (lhOf (wOf s)))) :=
    (poly_wOf.comp (poly_lhOf.comp (polyScan _ _ _))).comp (polyScan _ _ _)
  exact (polyPair' hI hB).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

theorem poly_cnt3s : IsPolyTime (fun s => cnt3 (xOf s) (wOf s)) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hI : IsPolyTime (fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (kbOf (xOf s))) ++
      normList (wsrOf (xOf s)) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat (slOf (wOf s)))) :=
    polyAppend (polyAppend (poly_xOf.comp (poly_kbOf.comp (hN.comp polyDelimit)))
      (poly_xOf.comp (poly_wsrOf.comp (polyBlocks _ _ _))))
      (poly_wOf.comp (poly_slOf.comp (hN.comp polyDelimit)))
  have hB : IsPolyTime (fun s => evenBits (lhOf (wOf s)) ++ [true]) :=
    polyAppend (poly_wOf.comp (poly_lhOf.comp (polyScan _ _ _))) (isPolyTime_const [true])
  exact (polyPair' hI hB).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

theorem poly_okF : IsPolyTime okF := by
  have h1 : IsPolyTime (fun s => vx (xOf s)) := poly_xOf.comp poly_vx
  have h2 : IsPolyTime (fun s => vw (wOf s)) := poly_wOf.comp poly_vw
  have h3 : IsPolyTime (fun s => evOK (wOf s)) := poly_wOf.comp poly_evOK
  have h4 : IsPolyTime (fun s => cnt1 (xOf s)) := poly_xOf.comp poly_cnt1
  exact (((((h1.combine Bool.and h2).combine Bool.and h3).combine Bool.and h4).combine Bool.and
    poly_cnt2s).combine Bool.and poly_cnt3s)

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
