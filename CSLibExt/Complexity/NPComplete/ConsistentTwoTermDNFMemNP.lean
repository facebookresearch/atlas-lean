/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# CONSISTENT 2-TERM DNF belongs to NP

An instance gives the number `n` of variables and the positive and negative examples. A
certificate is a DNF formula `φ`, a list of terms, each a list of literals `(v, b)`. The check
`check i φ` asks that `φ` has at most two terms, that each literal names a variable below `n`,
that every example has length `n`, and that `φ` is true on every positive example and false on
every negative example.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  consistent formula, and a well-formed instance with a consistent formula passes a short
  certificate: the empty formula when there is no positive example, and otherwise the same
  formula with the literals of each term listed once, in the order of their variables. The
  certificate has at most `40 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `consistentTwoTermDNF_mem_NP`: CONSISTENT 2-TERM DNF belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: a DNF formula, a list of terms, each a list of literals `(v, b)`. -/
private abbrev Certificate := List (List (ℕ × Bool))

/-- A literal `(v, b)` holds on an example `x` when entry `v` of `x` is `b`, a missing entry
reading as `false`. -/
private def litHolds (x : List Bool) (l : ℕ × Bool) : Bool :=
  x.getD l.1 false == l.2

/-- All literals of a term hold on an example. -/
private def termHolds (x : List Bool) (t : List (ℕ × Bool)) : Bool :=
  t.all (litHolds x)

/-- Some term of a formula holds on an example. -/
private def sat (x : List Bool) (φ : Certificate) : Bool :=
  φ.any (termHolds x)

private theorem sat_iff (x : List Bool) (φ : Certificate) :
    sat x φ = true ↔ dnfSat (assignment x) φ := by
  simp [sat, termHolds, litHolds, dnfSat, assignment]

/-- The check of a certificate against a decoded instance. -/
private def check (i : ConsistentTwoTermDNFInstance) (φ : Certificate) : Bool :=
  !decide (2 < φ.length) && φ.all (fun t => t.all fun l => decide (l.1 < i.1)) &&
    i.2.1.all (fun x => decide (x.length = i.1)) &&
    i.2.2.all (fun x => decide (x.length = i.1)) &&
    i.2.1.all (fun x => sat x φ) && i.2.2.all (fun x => !sat x φ)

/-- **Soundness.** A passing certificate gives a well-formed instance with a consistent
formula. -/
private theorem check_sound {i : ConsistentTwoTermDNFInstance} {φ : Certificate}
    (h : check i φ = true) : WellFormed i ∧ ConsistentTwoTermDNFFeasible i := by
  obtain ⟨n, pos, neg⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hlen, hlit⟩, hpl⟩, hnl⟩, hpos⟩, hneg⟩ := h
  refine ⟨fun x hx => ?_, φ, by omega, hlit, fun x hx => (sat_iff x φ).1 (hpos x hx),
    fun x hx hs => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact hpl x hx
    · exact hnl x hx
  · have h₁ := hneg x hx
    rw [(sat_iff x φ).2 hs] at h₁
    exact Bool.false_ne_true h₁.symm

/-- The literals of a term that name a variable below `n`, each listed once, in the order of
their variables: at most two per variable. -/
private def canon (n : ℕ) (t : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (List.range n).flatMap fun v => ([(v, true), (v, false)] : List (ℕ × Bool)).filter (· ∈ t)

private theorem mem_canon {n : ℕ} {t : List (ℕ × Bool)} {l : ℕ × Bool} :
    l ∈ canon n t ↔ l ∈ t ∧ l.1 < n := by
  obtain ⟨v, b⟩ := l
  simp only [canon, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht⟩ <;> exact ⟨ht, hw⟩
  · rintro ⟨ht, hv⟩
    cases b
    · exact ⟨v, hv, Or.inr ⟨rfl, rfl⟩, ht⟩
    · exact ⟨v, hv, Or.inl ⟨rfl, rfl⟩, ht⟩

private theorem length_canon_le (n : ℕ) (t : List (ℕ × Bool)) : (canon n t).length ≤ 2 * n := by
  induction n with
  | zero => simp [canon]
  | succ n ih =>
    have h₂ := List.length_filter_le (· ∈ t) ([(n, true), (n, false)] : List (ℕ × Bool))
    simp only [canon, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih h₂ ⊢
    simp only [List.length_cons, List.length_nil] at h₂
    omega

private theorem termHolds_canon {n : ℕ} {t : List (ℕ × Bool)} (ht : ∀ l ∈ t, l.1 < n)
    (x : List Bool) : termHolds x (canon n t) = termHolds x t := by
  rw [Bool.eq_iff_iff]
  simp only [termHolds, List.all_eq_true, mem_canon]
  exact ⟨fun h l hl => h l ⟨hl, ht l hl⟩, fun h l hl => h l hl.1⟩

private theorem sat_canon {n : ℕ} {φ : Certificate} (hφ : ∀ t ∈ φ, ∀ l ∈ t, l.1 < n)
    (x : List Bool) : sat x (φ.map (canon n)) = sat x φ := by
  rw [Bool.eq_iff_iff]
  simp only [sat, List.any_map, List.any_eq_true, Function.comp_apply]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rwa [termHolds_canon (hφ t ht)] at h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rwa [termHolds_canon (hφ t ht)]⟩

/-- The certificate of a consistent formula: the empty formula when there is no positive
example, and otherwise the same formula with the literals of each term listed once, in the order
of their variables. -/
private def certificateOf (i : ConsistentTwoTermDNFInstance) (φ : Certificate) : Certificate :=
  if i.2.1.isEmpty then [] else φ.map (canon i.1)

/-- **Completeness.** A well-formed instance with a consistent formula passes the certificate of
that formula. -/
private theorem check_complete {i : ConsistentTwoTermDNFInstance} (hw : WellFormed i)
    {φ : Certificate} (hφ₁ : φ.length ≤ 2) (hφ₂ : ∀ t ∈ φ, ∀ l ∈ t, l.1 < i.1)
    (hpos : ∀ x ∈ i.2.1, dnfSat (assignment x) φ) (hneg : ∀ x ∈ i.2.2, ¬ dnfSat (assignment x) φ) :
    check i (certificateOf i φ) = true := by
  obtain ⟨n, pos, neg⟩ := i
  dsimp only at hφ₂ hpos hneg
  have hpl : ∀ x ∈ pos, x.length = n := fun x hx => hw x (List.mem_append_left _ hx)
  have hnl : ∀ x ∈ neg, x.length = n := fun x hx => hw x (List.mem_append_right _ hx)
  simp only [check, certificateOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true]
  by_cases hp : pos.isEmpty
  · have hp' : pos = [] := List.isEmpty_iff.1 hp
    subst hp'
    simp only [hp, ite_true, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    refine ⟨⟨by omega, hnl⟩, fun x _ => ?_⟩
    simp [sat]
  · simp only [hp, Bool.false_eq_true, ite_false, List.length_map]
    refine ⟨⟨⟨⟨⟨by omega, ?_⟩, hpl⟩, hnl⟩, fun x hx => ?_⟩, fun x hx => ?_⟩
    · intro t' ht' l hl
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht'
      exact (mem_canon.1 hl).2
    · rw [sat_canon hφ₂, sat_iff]
      exact hpos x hx
    · rw [sat_canon hφ₂]
      cases h : sat x φ
      · rfl
      · exact absurd ((sat_iff x φ).1 h) (hneg x hx)

/-! ### The check on raw bit strings -/

/-- A literal `L` holding on an example `X`, read on `delimit X ++ L`. -/
private def litRaw (X L : List Bool) : Bool :=
  (if frameLt (firstFrame L) X then (frameAt (firstFrame L) X).headD false else false) ==
    (afterFrame L).headD false

/-- All literals of a term `T` holding on an example `X`, read on `delimit X ++ T`. -/
private def termRaw (X T : List Bool) : Bool :=
  allF litRaw X T

/-- A formula `W` true on an example `X`, read on `delimit W ++ X`. -/
private def posRaw (W X : List Bool) : Bool :=
  anyF termRaw X W

/-- A formula `W` false on an example `X`, read on `delimit W ++ X`. -/
private def negRaw (W X : List Bool) : Bool :=
  !anyF termRaw X W

/-- A literal `L` naming a variable below `N`, read on `delimit N ++ L`. -/
private def litBoundRaw (N L : List Bool) : Bool :=
  decide (decodeNat (firstFrame L) < decodeNat N)

/-- All literals of a term `T` naming a variable below `N`, read on `delimit N ++ T`. -/
private def termBoundRaw (N T : List Bool) : Bool :=
  allF litBoundRaw N T

/-- An example `X` of length `N`, read on `delimit N ++ X`. -/
private def lengthRaw (N X : List Bool) : Bool :=
  frameCountEq N X

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !frameLt (bitEncode (2 : ℕ)) w && allF termBoundRaw (firstFrame x) w &&
    allF lengthRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF lengthRaw (firstFrame x) (afterFrame (afterFrame x)) &&
    allF posRaw w (firstFrame (afterFrame x)) && allF negRaw w (afterFrame (afterFrame x))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConsistentTwoTermDNFInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem litRaw_eq {X L : List Bool} {x : List Bool} {l : ℕ × Bool}
    (hX : bitDecode X = some x) (hL : bitDecode L = some l) : litRaw X L = litHolds x l := by
  obtain ⟨v, b⟩ := l
  obtain ⟨hv, hb⟩ := decode_pair_fields hL
  have ev := decodeNat_eq_of_decode hv
  simp only [litRaw, litHolds, frameLt_decode hX, ev, bool_eq_of_decode hb, List.headD_cons]
  by_cases hlt : v < x.length
  · have hfa := frameAt_decode hX (j := firstFrame L) (by rw [ev]; exact hlt)
    simp only [ev] at hfa
    simp only [hlt, decide_true, ite_true, bool_eq_of_decode hfa, List.headD_cons,
      List.getD_eq_getElem _ _ hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false,
      List.getD_eq_default _ _ (not_lt.1 hlt)]

private theorem termRaw_eq {X T : List Bool} {x : List Bool} {t : List (ℕ × Bool)}
    (hX : bitDecode X = some x) (hT : bitDecode T = some t) : termRaw X T = termHolds x t := by
  simp only [termRaw, termHolds]
  exact allF_decode hT fun L l hL => litRaw_eq hX hL

private theorem satRaw_eq {X W : List Bool} {x : List Bool} {φ : Certificate}
    (hX : bitDecode X = some x) (hW : bitDecode W = some φ) : anyF termRaw X W = sat x φ := by
  simp only [sat]
  exact anyF_decode hW fun T t hT => termRaw_eq hX hT

private theorem termBoundRaw_eq {N T : List Bool} {t : List (ℕ × Bool)}
    (hT : bitDecode T = some t) :
    termBoundRaw N T = t.all fun l => decide (l.1 < decodeNat N) := by
  simp only [termBoundRaw]
  refine allF_decode hT fun L l hL => ?_
  obtain ⟨v, b⟩ := l
  obtain ⟨hv, -⟩ := decode_pair_fields hL
  simp only [litBoundRaw, decodeNat_eq_of_decode hv]

private theorem decodeNat_two : decodeNat (bitEncode (2 : ℕ)) = 2 :=
  decodeNat_eq_of_decode (bitDecode_bitEncode 2)

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ConsistentTwoTermDNFInstance} {φ : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some φ) : checkRaw x w = check i φ := by
  obtain ⟨n, pos, neg⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hP, hNg⟩ := decode_pair_fields hx₁
  have en := decodeNat_eq_of_decode hN
  simp only [checkRaw, check]
  rw [frameLt_decode hw, decodeNat_two,
    allF_decode hw (fun T t hT => by rw [termBoundRaw_eq hT, en]),
    allF_decode hP (fun X x hX => by rw [lengthRaw, frameCountEq_decode hX, en]),
    allF_decode hNg (fun X x hX => by rw [lengthRaw, frameCountEq_decode hX, en]),
    allF_decode hP (fun X x hX => by rw [posRaw, satRaw_eq hX hw]),
    allF_decode hNg (fun X x hX => by rw [negRaw, satRaw_eq hX hw])]

private theorem verify_of_decode {x w : List Bool} {i : ConsistentTwoTermDNFInstance}
    {φ : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some φ) :
    verify (x, w) = check i φ := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ConsistentTwoTermDNFInstance) x = none) (w : List Bool) :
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
  have hLit : IsPolyTime fun s => litRaw (firstFrame s) (afterFrame s) :=
    combine (· == ·)
      (polyIteB (polyFrameLt (hA.comp hF) hF) (polyHead (polyFrameAt (hA.comp hF) hF))
        (polyHead (polyConst [])))
      (polyHead (hA.comp hA))
  have hTerm : IsPolyTime fun s => termRaw (firstFrame s) (afterFrame s) :=
    polyAllF hLit hF hA
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hTerm hA hF
  have hNeg : IsPolyTime fun s => negRaw (firstFrame s) (afterFrame s) :=
    polyNotB hPos
  have hLB : IsPolyTime fun s => litBoundRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hF) hF
  have hTB : IsPolyTime fun s => termBoundRaw (firstFrame s) (afterFrame s) :=
    polyAllF hLB hF hA
  have hLen : IsPolyTime fun s => lengthRaw (firstFrame s) (afterFrame s) :=
    polyFrameCountEq hF hA
  have hN := hX.comp hF
  have hP := (hX.comp hA).comp hF
  have hNg := (hX.comp hA).comp hA
  have h₁ := polyNotB (polyFrameLt (polyConst (bitEncode (2 : ℕ))) hW)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h₁ (polyAllF hTB hN hW)) (polyAllF hLen hN hP)) (polyAllF hLen hN hNg))
    (polyAllF hPos hW hP)) (polyAllF hNeg hW hNg)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ConsistentTwoTermDNFInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_bool))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The encoding of a list whose entries have encodings of length at most `k`.
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (k : ℕ) :
    ∀ (as : List α), (∀ a ∈ as, (bitEncode a).length ≤ k) →
      (bitEncode as).length ≤ as.length * (2 * k + 1)
  | [], _ => by change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | a :: as, h => by
    have ha := h a (by simp)
    have hs := length_bitEncode_list_le k as fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- A literal that names a variable below `n` has an encoding of at most `2 n + 2` bits.
private theorem length_bitEncode_lit_le {n : ℕ} {l : ℕ × Bool} (hl : l.1 < n) :
    (bitEncode l).length ≤ 2 * n + 2 := by
  obtain ⟨v, b⟩ := l
  change (delimit (bitEncode v) ++ bitEncode b).length ≤ _
  have hs : v.size ≤ v := Nat.size_le.2 Nat.lt_two_pow_self
  have hv : (bitEncode v).length = v.size := BinaryNatEncoding.length_encodeNat v
  have hb : (bitEncode b).length = 1 := rfl
  simp only [List.length_append, length_delimit, hv, hb]
  dsimp only at hl
  omega

/-- **The certificate is short.** The certificate of a consistent formula of a well-formed
instance is at most `40 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : ConsistentTwoTermDNFInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {φ : Certificate} (hφ : φ.length ≤ 2) :
    (bitEncode (certificateOf i φ)).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨n, pos, neg⟩ := i
  unfold certificateOf
  dsimp only
  by_cases hp : pos.isEmpty
  · simp only [hp, ite_true]
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  · simp only [hp, Bool.false_eq_true, ite_false]
    -- Some positive example has length `n`, and it is part of the input.
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil pos (by simpa using hp)
    have hyn : y.length = n := hw y (List.mem_append_left _ hy)
    obtain ⟨Np, r, hxe, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    obtain ⟨Pp, Ngp, hre, hPp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
    have hsum := sum_le_of_decode (α := List Bool) List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hPp
    have hy' : y.length ≤ (pos.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hy)
    have hn : n ≤ x.length := by
      rw [hxe, hre]
      simp only [List.length_append, length_delimit]
      omega
    -- Each term lists at most `2 n` literals, each with an encoding of at most `2 n + 2` bits.
    have hterm : ∀ t ∈ φ.map (canon n), (bitEncode t).length ≤ 2 * n * (2 * (2 * n + 2) + 1) := by
      intro t' ht'
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht'
      refine (length_bitEncode_list_le _ _ fun l hl => length_bitEncode_lit_le
        (mem_canon.1 hl).2).trans ?_
      exact Nat.mul_le_mul_right _ (length_canon_le n t)
    have hφ' := length_bitEncode_list_le _ _ hterm
    rw [List.length_map] at hφ'
    have h₁ : φ.length * (2 * (2 * n * (2 * (2 * n + 2) + 1)) + 1) ≤
        2 * (2 * (2 * n * (2 * (2 * n + 2) + 1)) + 1) := Nat.mul_le_mul_right _ hφ
    have h₂ : 2 * (2 * (2 * n * (2 * (2 * n + 2) + 1)) + 1) ≤ 40 * (x.length + 1) ^ 2 := by
      nlinarith
    exact hφ'.trans (h₁.trans h₂)

/-- **CONSISTENT 2-TERM DNF belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem consistentTwoTermDNF_mem_NP :
    consistentTwoTermDNFDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConsistentTwoTermDNFInstance) x with
  | none =>
    simp [consistentTwoTermDNFDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [consistentTwoTermDNFDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, φ, hφ₁, hφ₂, hpos, hneg⟩
      refine ⟨bitEncode (certificateOf i φ), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw hφ₁
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hφ₁ hφ₂ hpos hneg
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some φ =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF
