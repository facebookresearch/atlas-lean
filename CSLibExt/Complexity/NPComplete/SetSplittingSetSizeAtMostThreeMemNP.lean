/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SET SPLITTING with sets of size at most 3 belongs to NP

A certificate is a list `L` of natural numbers, read as the part `S₁ = {e : e ∈ L}`. The check
`check i L` asks that every set of the instance has at most three entries, no repeated entry and
only entries below `n`, that every entry of `L` is below `n`, and that every set has an entry in
`L` and an entry outside `L`. A set has at most three entries, so it has no repeated entry exactly
when its entries at positions `0`, `1` and `2` that exist are pairwise different: three
comparisons, made with the polynomial-time loops over frames.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with the
  splitting part `{e : e ∈ L}`, and a well-formed instance with a splitting part `S₁` passes the
  certificate that lists, set by set, the entries lying in `S₁`, which has at most `(|x| + 1)²`
  bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `setSplittingSetSizeAtMostThree_mem_NP`: SET SPLITTING with sets of size at most 3 belongs to
  NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open SetSplitting (SetSplittingInstance SetSplittingFeasible)

/-! ### The check on decoded instances -/

/-- The certificate: the entries of the part `S₁`. -/
private abbrev Certificate := List ℕ

/-- The entry `e` is an entry of the certificate `L`. -/
private def inCert (L : Certificate) (e : ℕ) : Bool :=
  L.any fun y => decide (e = y)

/-- The entries of a list `s` at positions `0` and `1` differ if `s` has two entries, and both
differ from the entry at position `2` if `s` has three entries. -/
private def distinct3 (s : List ℕ) : Bool :=
  (!decide (1 < s.length) || !decide (s.getD 0 0 = s.getD 1 0)) &&
    (!decide (2 < s.length) ||
      (!decide (s.getD 0 0 = s.getD 2 0) && !decide (s.getD 1 0 = s.getD 2 0)))

/-- A set `s` has at most three entries, no repeated entry and only entries below `n`, and it has
an entry in the certificate `L` and an entry outside it. -/
private def setOk (n : ℕ) (L : Certificate) (s : List ℕ) : Bool :=
  !decide (3 < s.length) && distinct3 s && s.all (fun e => decide (e < n)) &&
    s.any (inCert L) && s.any fun e => !inCert L e

/-- The check of a certificate against a decoded instance. -/
private def check (i : SetSplittingInstance) (L : Certificate) : Bool :=
  i.2.all (setOk i.1 L) && L.all fun e => decide (e < i.1)

/-- A list of at most three entries passes `distinct3` exactly when it has no repeated entry. -/
private theorem distinct3_iff {s : List ℕ} (hs : s.length ≤ 3) :
    distinct3 s = true ↔ s.Nodup := by
  match s, hs with
  | [], _ => simp [distinct3]
  | [_], _ => simp [distinct3]
  | [a, b], _ => simp [distinct3]
  | [a, b, c], _ => simp [distinct3]; tauto
  | _ :: _ :: _ :: _ :: _, hs => simp only [List.length_cons] at hs; omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a splitting part. -/
private theorem check_sound {i : SetSplittingInstance} {L : Certificate}
    (h : check i L = true) : WellFormed i ∧ SetSplittingFeasible i := by
  obtain ⟨n, C⟩ := i
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hC, hL⟩ := h
  have hs : ∀ s ∈ C, s.length ≤ 3 ∧ s.Nodup ∧ (∀ e ∈ s, e < n) ∧ (∃ e ∈ s, e ∈ L) ∧
      ∃ e ∈ s, e ∉ L := by
    intro s hsC
    have h := hC s hsC
    simp only [setOk, inCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, List.any_eq_false,
      exists_eq_right'] at h
    obtain ⟨⟨⟨⟨hlen, hd⟩, hlt⟩, x, hx, hxL⟩, z, hz, hzL⟩ := h
    exact ⟨hlen, (distinct3_iff hlen).1 hd, hlt, ⟨x, hx, hxL⟩, z, hz, fun h => hzL z h rfl⟩
  refine ⟨⟨fun s hsC => ⟨(hs s hsC).2.1, (hs s hsC).2.2.1⟩, fun s hsC => (hs s hsC).1⟩,
    L.toFinset, fun v hv => hL v (List.mem_toFinset.mp hv), fun s hsC => ?_⟩
  obtain ⟨-, -, -, ⟨x, hx, hxL⟩, y, hy, hyL⟩ := hs s hsC
  exact ⟨⟨x, hx, List.mem_toFinset.mpr hxL⟩, y, hy, fun h => hyL (List.mem_toFinset.mp h)⟩

/-- The certificate of a part `S`: the entries of the sets `C` that lie in `S`, set by set. -/
private def certificateOf (C : List (List ℕ)) (S : Finset ℕ) : Certificate :=
  C.flatten.filter fun e => decide (e ∈ S)

private theorem mem_certificateOf {C : List (List ℕ)} {S : Finset ℕ} {e : ℕ} :
    e ∈ certificateOf C S ↔ (∃ s ∈ C, e ∈ s) ∧ e ∈ S := by
  simp only [certificateOf, List.mem_filter, List.mem_flatten, decide_eq_true_eq]

/-- **Completeness.** A well-formed instance with a splitting part `S` passes the certificate of
`S`. -/
private theorem check_complete {i : SetSplittingInstance} (hw : WellFormed i) {S : Finset ℕ}
    (hS : ∀ v ∈ S, v < i.1) (hsplit : ∀ s ∈ i.2, (∃ x ∈ s, x ∈ S) ∧ ∃ y ∈ s, y ∉ S) :
    check i (certificateOf i.2 S) = true := by
  obtain ⟨n, C⟩ := i
  obtain ⟨hwf, hlen⟩ := hw
  dsimp only at hS hsplit hwf hlen ⊢
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun s hsC => ?_, fun e he => hS e (mem_certificateOf.1 he).2⟩
  obtain ⟨hnd, hlt⟩ := hwf s hsC
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS⟩ := hsplit s hsC
  have hl := hlen s hsC
  simp only [setOk, inCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, List.any_eq_false,
    exists_eq_right']
  refine ⟨⟨⟨⟨hl, (distinct3_iff hl).2 hnd⟩, hlt⟩, x, hx,
    mem_certificateOf.2 ⟨⟨s, hsC, hx⟩, hxS⟩⟩, y, hy, fun z hz hyz => hyS ?_⟩
  subst hyz
  exact (mem_certificateOf.1 hz).2

/-! ### The check on raw bit strings -/

/-- Two binary payloads `a` and `b` with equal values. -/
private def natEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat a = decodeNat b)

/-- An entry `e` below the bound `N`, read on `delimit N ++ e`. -/
private def ltRaw (N e : List Bool) : Bool :=
  decide (decodeNat e < decodeNat N)

/-- An entry `e` of the certificate `L`, read on `delimit L ++ e`. -/
private def inCertRaw (L e : List Bool) : Bool :=
  anyF natEqRaw e L

/-- An entry `e` outside the certificate `L`, read on `delimit L ++ e`. -/
private def notInCertRaw (L e : List Bool) : Bool :=
  !inCertRaw L e

/-- The entries of a set `s` at positions `0`, `1` and `2` that exist are pairwise different. -/
private def distinct3Raw (s : List Bool) : Bool :=
  (!frameLt (encodeNat 1) s ||
      !natEqRaw (frameAt (encodeNat 0) s) (frameAt (encodeNat 1) s)) &&
    (!frameLt (encodeNat 2) s ||
      (!natEqRaw (frameAt (encodeNat 0) s) (frameAt (encodeNat 2) s) &&
        !natEqRaw (frameAt (encodeNat 1) s) (frameAt (encodeNat 2) s)))

/-- A set `s`, read on `delimit (delimit N ++ L) ++ s`. -/
private def setOkRaw (c s : List Bool) : Bool :=
  !frameLt (encodeNat 3) s && distinct3Raw s && allF ltRaw (firstFrame c) s &&
    anyF inCertRaw (afterFrame c) s && anyF notInCertRaw (afterFrame c) s

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF setOkRaw (delimit (firstFrame x) ++ w) (afterFrame x) && allF ltRaw (firstFrame x) w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SetSplittingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem inCertRaw_eq {w e : List Bool} {L : Certificate} {v : ℕ}
    (hw : bitDecode w = some L) (he : bitDecode (α := ℕ) e = some v) :
    inCertRaw w e = inCert L v := by
  simp only [inCertRaw, inCert]
  rw [anyF_decode hw]
  intro b a hb
  simp only [natEqRaw, decodeNat_eq_of_decode he, decodeNat_eq_of_decode hb]

private theorem distinct3Raw_eq {s : List Bool} {sl : List ℕ} (hs : bitDecode s = some sl) :
    distinct3Raw s = distinct3 sl := by
  have hat : ∀ k, k < sl.length → decodeNat (frameAt (encodeNat k) s) = sl.getD k 0 := by
    intro k hk
    have h := frameAt_decode hs (j := encodeNat k) (by rwa [decode_encodeNat])
    rw [decodeNat_eq_of_decode h, List.getD_eq_getElem _ _ hk]
    simp only [decode_encodeNat]
  simp only [distinct3Raw, distinct3, frameLt_decode hs, decode_encodeNat]
  by_cases h1 : 1 < sl.length
  · by_cases h2 : 2 < sl.length
    · simp only [natEqRaw, hat 0 (by omega), hat 1 h1, hat 2 h2]
    · simp only [natEqRaw, hat 0 (by omega), hat 1 h1, h2, decide_false, Bool.not_false,
        Bool.true_or]
  · have h2 : ¬2 < sl.length := by omega
    simp only [h1, h2, decide_false, Bool.not_false, Bool.true_or, Bool.and_self]

private theorem setOkRaw_eq (N w s : List Bool) {L : Certificate} {sl : List ℕ}
    (hw : bitDecode w = some L) (hs : bitDecode s = some sl) :
    setOkRaw (delimit N ++ w) s = setOk (decodeNat N) L sl := by
  simp only [setOkRaw, setOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hs,
    decode_encodeNat, distinct3Raw_eq hs]
  rw [allF_decode (Q := fun e => decide (e < decodeNat N)) hs
      (fun b a hb => by simp only [ltRaw, decodeNat_eq_of_decode hb]),
    anyF_decode (Q := inCert L) hs (fun b a hb => inCertRaw_eq hw hb),
    anyF_decode (Q := fun e => !inCert L e) hs
      (fun b a hb => by simp only [notInCertRaw, inCertRaw_eq hw hb])]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : SetSplittingInstance} {L : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) : checkRaw x w = check i L := by
  obtain ⟨n, C⟩ := i
  obtain ⟨hN, hC⟩ := decode_pair_fields hx
  have en := decodeNat_eq_of_decode hN
  simp only [checkRaw, check]
  rw [allF_decode (Q := setOk (decodeNat (firstFrame x)) L) hC
      (fun s sl hs => setOkRaw_eq _ w s hw hs),
    allF_decode (Q := fun e => decide (e < decodeNat (firstFrame x))) hw
      (fun b a hb => by simp only [ltRaw, decodeNat_eq_of_decode hb]), en]

private theorem verify_of_decode {x w : List Bool} {i : SetSplittingInstance} {L : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) : verify (x, w) = check i L := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := SetSplittingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc (k : ℕ) : IsPolyTime fun _ : List Bool => encodeNat k :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hF hA
  have hIn : IsPolyTime fun s => inCertRaw (firstFrame s) (afterFrame s) := polyAnyF hEq hA hF
  have hOut : IsPolyTime fun s => notInCertRaw (firstFrame s) (afterFrame s) := polyNotB hIn
  have hBig (k : ℕ) : IsPolyTime fun s => !frameLt (encodeNat k) (afterFrame s) :=
    polyNotB (polyFrameLt (hc k) hA)
  have hNe (j k : ℕ) : IsPolyTime fun s =>
      !natEqRaw (frameAt (encodeNat j) (afterFrame s)) (frameAt (encodeNat k) (afterFrame s)) :=
    polyNotB (polyNatEq (polyFrameAt (hc j) hA) (polyFrameAt (hc k) hA))
  have hDist : IsPolyTime fun s => distinct3Raw (afterFrame s) :=
    combine Bool.and (combine Bool.or (hBig 1) (hNe 0 1))
      (combine Bool.or (hBig 2) (combine Bool.and (hNe 0 2) (hNe 1 2)))
  have hSet : IsPolyTime fun s => setOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (hBig 3) hDist)
      (polyAllF hLt (hF.comp hF) hA)) (polyAnyF hIn (hF.comp hA) hA))
      (polyAnyF hOut (hF.comp hA) hA)
  exact combine Bool.and (polyAllF hSet (polyPack (hX.comp hF) hW) (hX.comp hA))
    (polyAllF hLt (hX.comp hF) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable SetSplittingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a part whose elements lie below `n` is at
most `(|x| + 1)²` bits long on an encoding `x` of the instance. -/
private theorem length_certificateOf_le {x : List Bool} {i : SetSplittingInstance}
    (hx : bitDecode x = some i) {S : Finset ℕ} (hS : ∀ v ∈ S, v < i.1) :
    (bitEncode (certificateOf i.2 S)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, C⟩ := i
  obtain ⟨Np, Cp, rfl, hNp, hCp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hS ⊢
  have hcount : (certificateOf C S).length ≤ Cp.length :=
    calc (certificateOf C S).length ≤ C.flatten.length := List.length_filter_le _ _
      _ = (C.map List.length).sum := List.length_flatten
      _ ≤ Cp.length := sum_le_of_decode List.length
          (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hCp
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have hsize : ∀ e ∈ certificateOf C S, e.size ≤ n.size := fun e he =>
    Nat.size_le_size (hS e (mem_certificateOf.1 he).2).le
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hsize
  have h₁ : (certificateOf C S).length * (2 * n.size + 1) ≤ Cp.length * (2 * Np.length + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **SET SPLITTING belongs to NP for sets of size at most 3.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem setSplittingSetSizeAtMostThree_mem_NP :
    setSplittingSetSizeAtMostThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SetSplittingInstance) x with
  | none =>
    simp [setSplittingSetSizeAtMostThreeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [setSplittingSetSizeAtMostThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hsplit⟩
      refine ⟨bitEncode (certificateOf i.2 S), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hS
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hsplit
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some L =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThree
