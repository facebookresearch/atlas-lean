/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixDominationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MATRIX DOMINATION belongs to NP

A certificate is a pair `(T, R)`: `T` lists the positions `(r, c)` of the chosen entries, and `R`
lists the indices `0, 1, …, n - 1`. The check `check i (T, R)` asks that the instance is well
formed, that `T` has at most `K` positions and that each of them is a non-zero entry of `M`, that
`R` has `n` elements `R₀ < R₁ < ⋯ < R_{n-1} < n`, so that `R` lists every index below `n`, and
that every non-zero entry `(r, c)` with `r` and `c` in `R` shares its row or its column with a
position of `T`. The list `R` lets the check visit every entry of `M` by its indices, written in
binary.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance in which the
  positions of `T` form a set of at most `K` non-zero entries that dominates all others, and a
  well-formed instance with such a set `C` passes the certificate of `C`, which has at most
  `16 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `matrixDomination_mem_NP`: MATRIX DOMINATION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDomination

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the positions `(r, c)` of the chosen entries, and the indices
`0, 1, …, n - 1`. -/
private abbrev Certificate := List (ℕ × ℕ) × List ℕ

/-- Entry `(r, c)` of `M` is `1`, with the row and the column tested against the bounds first. -/
private def entryB (M : List (List Bool)) (r c : ℕ) : Bool :=
  decide (r < M.length) && decide (c < (M.getD r []).length) && (M.getD r []).getD c false

/-- Some position of `T` lies in the row `r` or in the column `c`. -/
private def hits (T : List (ℕ × ℕ)) (r c : ℕ) : Bool :=
  T.any fun p => decide (p.1 = r) || decide (p.2 = c)

/-- The check of a certificate `(T, R)` against a decoded instance `(n, M, K)`. -/
private def check (i : MatrixDominationInstance) (W : Certificate) : Bool :=
  decide (i.2.1.length = i.1) && i.2.1.all (fun row => decide (row.length = i.1)) &&
    decide (0 < i.2.2) && decide (W.1.length ≤ i.2.2) &&
    W.1.all (fun p => entryB i.2.1 p.1 p.2) && decide (W.2.length = i.1) &&
    (W.2.zip (W.2 ++ [i.1]).tail).all (fun p => decide (p.1 < p.2)) &&
    W.2.all fun r => W.2.all fun c => !entryB i.2.1 r c || hits W.1 r c

private theorem entryB_eq (M : List (List Bool)) (r c : ℕ) :
    entryB M r c = (M.getD r []).getD c false := by
  unfold entryB
  by_cases hr : r < M.length
  · by_cases hc : c < (M.getD r []).length
    · simp only [hr, hc, decide_true, Bool.true_and]
    · rw [List.getD_eq_default _ _ (not_lt.mp hc)]
      simp only [Bool.and_false]
  · rw [List.getD_eq_default _ _ (not_lt.mp hr)]
    simp [hr]

/-- A non-zero entry of a well-formed instance has its row and its column below `n`. -/
private theorem lt_of_entry {i : MatrixDominationInstance} (hw : WellFormed i) {r c : ℕ}
    (h : Entry i r c) : r < i.1 ∧ c < i.1 := by
  obtain ⟨n, M, K⟩ := i
  obtain ⟨hMn, hrows, -⟩ := hw
  simp only [Entry] at h
  dsimp only at hMn hrows ⊢
  by_cases hr : r < M.length
  · rw [List.getD_eq_getElem _ _ hr] at h
    by_cases hc : c < M[r].length
    · exact ⟨hMn ▸ hr, hrows _ (List.getElem_mem hr) ▸ hc⟩
    · rw [List.getD_eq_default _ _ (not_lt.mp hc)] at h
      exact absurd h Bool.false_ne_true
  · rw [List.getD_eq_default _ _ (not_lt.mp hr)] at h
    simp at h

/-- `R₀ < R₁ < ⋯ < R_{k-1} < n` makes `R` increasing with entries below `n`. -/
private theorem pairwise_of_chain {n : ℕ} : ∀ {R : List ℕ},
    (∀ p ∈ R.zip (R ++ [n]).tail, p.1 < p.2) → R.Pairwise (· < ·) ∧ ∀ x ∈ R, x < n
  | [], _ => by simp
  | [a], h => by simpa using h
  | a :: b :: R, h => by
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp] at h
    obtain ⟨hab, h⟩ := h
    obtain ⟨hp, hlt⟩ := pairwise_of_chain (R := b :: R) (by simpa using h)
    refine ⟨List.Pairwise.cons (fun x hx => ?_) hp, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact hab.trans (List.rel_of_pairwise_cons hp hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hab.trans (hlt _ List.mem_cons_self)
      · exact hlt x hx

/-- A list of `n` naturals with `R₀ < R₁ < ⋯ < R_{n-1} < n` lists every index below `n`. -/
private theorem mem_of_chain {R : List ℕ} {n : ℕ} (hlen : R.length = n)
    (h : ∀ p ∈ R.zip (R ++ [n]).tail, p.1 < p.2) {k : ℕ} (hk : k < n) : k ∈ R := by
  classical
  obtain ⟨hp, hb⟩ := pairwise_of_chain h
  have hsub : R.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
  have hcard : (Finset.range n).card ≤ R.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup (hp.imp ne_of_lt), hlen]
  have hk' : k ∈ R.toFinset :=
    (Finset.eq_of_subset_of_card_le hsub hcard) ▸ Finset.mem_range.mpr hk
  exact List.mem_toFinset.mp hk'

/-- The indices `0, 1, …, n - 1` satisfy `0 < 1 < ⋯ < n - 1 < n`. -/
private theorem chain_range (n : ℕ) :
    ∀ p ∈ (List.range n).zip (List.range n ++ [n]).tail, p.1 < p.2 := by
  rw [← List.range_succ, List.range_succ_eq_map, List.tail_cons]
  intro p hp
  have h := List.zip_map' (f := id) (g := Nat.succ) (l := List.range n)
  rw [List.map_id] at h
  rw [h] at hp
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
  simp

/-- **Soundness.** A passing certificate gives a well-formed instance with a set of at most `K`
non-zero entries that dominates all others. -/
private theorem check_sound {i : MatrixDominationInstance} {W : Certificate}
    (h : check i W = true) : WellFormed i ∧ MatrixDominationFeasible i := by
  classical
  obtain ⟨n, M, K⟩ := i
  obtain ⟨T, R⟩ := W
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hMn, hrows⟩, hK⟩, hTK⟩, hT⟩, hRn⟩, hchain⟩, hdom⟩ := h
  have hw : WellFormed (n, M, K) := ⟨hMn, hrows, hK⟩
  refine ⟨hw, T.toFinset, (List.toFinset_card_le T).trans hTK, fun p hp => ?_,
    fun r c hrc => ?_⟩
  · have hp' := hT p (List.mem_toFinset.mp hp)
    rw [entryB_eq] at hp'
    exact hp'
  · obtain ⟨hr, hc⟩ := lt_of_entry hw hrc
    have hentry : entryB M r c = true := by rw [entryB_eq]; exact hrc
    rcases hdom r (mem_of_chain hRn hchain hr) c (mem_of_chain hRn hchain hc) with h | h
    · rw [hentry] at h
      exact absurd h (by decide)
    · simp only [hits, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨p, hp, hpr⟩ := h
      exact ⟨p, List.mem_toFinset.mpr hp, hpr⟩

/-- **Completeness.** A well-formed instance with a set `C` of at most `K` non-zero entries that
dominates all others passes the certificate `(C, (0, 1, …, n - 1))`. -/
private theorem check_complete {i : MatrixDominationInstance} (hw : WellFormed i)
    {C : Finset (ℕ × ℕ)} (hCK : C.card ≤ i.2.2) (hC : ∀ p ∈ C, Entry i p.1 p.2)
    (hdom : ∀ r c, Entry i r c → ∃ p ∈ C, p.1 = r ∨ p.2 = c) :
    check i (C.toList, List.range i.1) = true := by
  obtain ⟨n, M, K⟩ := i
  obtain ⟨hMn, hrows, hK⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨hMn, hrows⟩, hK⟩, ?_⟩, ?_⟩, List.length_range⟩, chain_range n⟩, ?_⟩
  · rw [Finset.length_toList]
    exact hCK
  · intro p hp
    rw [entryB_eq]
    exact hC p (Finset.mem_toList.mp hp)
  · intro r _ c _
    by_cases he : entryB M r c = true
    · right
      rw [entryB_eq] at he
      obtain ⟨p, hp, hpr⟩ := hdom r c he
      simp only [hits, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨p, Finset.mem_toList.mpr hp, hpr⟩
    · left
      simpa using he

/-! ### The check on raw bit strings -/

/-- Entry `(r, c)` of a matrix `M`, read on raw bit strings with the bounds tested first. -/
private def entryRaw (M r c : List Bool) : Bool :=
  frameLt r M && frameLt c (frameAt r M) && (frameAt c (frameAt r M)).headD false

/-- A position `p` that is a non-zero entry of `M`, read on `delimit M ++ p`. -/
private def posOkRaw (M p : List Bool) : Bool :=
  entryRaw M (firstFrame p) (afterFrame p)

/-- A position `p` in the row `r` or in the column `c`, read on `delimit (delimit r ++ c) ++ p`. -/
private def hitRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) ||
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

/-- The entry `(r, c)` is zero or shares its row or its column with a position of `T`, read on
`delimit (delimit M ++ delimit T ++ r) ++ c`. -/
private def colOkRaw (d c : List Bool) : Bool :=
  !entryRaw (firstFrame d) (afterFrame (afterFrame d)) c ||
    anyF hitRaw (delimit (afterFrame (afterFrame d)) ++ c) (firstFrame (afterFrame d))

/-- Each entry `(r, c)` with `c` in `R` is zero or shares its row or its column with a position of
`T`, read on `delimit (delimit M ++ delimit T ++ R) ++ r`. -/
private def rowOkRaw (d r : List Bool) : Bool :=
  allF colOkRaw (delimit (firstFrame d) ++ (delimit (firstFrame (afterFrame d)) ++ r))
    (afterFrame (afterFrame d))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame w) &&
    allF posOkRaw (firstFrame (afterFrame x)) (firstFrame w) &&
    frameCountEq (firstFrame x) (afterFrame w) &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] (afterFrame w)
      (afterFrame (afterFrame w ++ delimit (firstFrame x))) &&
    allF rowOkRaw
      (delimit (firstFrame (afterFrame x)) ++ (delimit (firstFrame w) ++ afterFrame w))
      (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MatrixDominationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem entryRaw_eq {Mw : List Bool} {M : List (List Bool)}
    (hM : bitDecode Mw = some M) (r c : List Bool) :
    entryRaw Mw r c = entryB M (decodeNat r) (decodeNat c) := by
  simp only [entryRaw, entryB, frameLt_decode hM]
  by_cases hr : decodeNat r < M.length
  · have hrow := frameAt_decode hM hr
    rw [frameLt_decode hrow, List.getD_eq_getElem _ _ hr]
    by_cases hc : decodeNat c < M[decodeNat r].length
    · rw [bool_eq_of_decode (frameAt_decode hrow hc), List.getD_eq_getElem _ _ hc]
      simp [hr, hc]
    · simp [hr, hc]
  · simp [hr]

private theorem posOkRaw_eq {Mw p : List Bool} {M : List (List Bool)} {q : ℕ × ℕ}
    (hM : bitDecode Mw = some M) (hp : bitDecode p = some q) :
    posOkRaw Mw p = entryB M q.1 q.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  rw [posOkRaw, entryRaw_eq hM, Option.some.inj h₁, Option.some.inj h₂]

private theorem hitRaw_eq (r c : List Bool) {p : List Bool} {q : ℕ × ℕ}
    (hp : bitDecode p = some q) :
    hitRaw (delimit r ++ c) p = (decide (q.1 = decodeNat r) || decide (q.2 = decodeNat c)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  simp only [hitRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂]

private theorem colOkRaw_eq {Mw Tw r c : List Bool} {M : List (List Bool)} {T : List (ℕ × ℕ)}
    (hM : bitDecode Mw = some M) (hT : bitDecode Tw = some T) :
    colOkRaw (delimit Mw ++ (delimit Tw ++ r)) c =
      (!entryB M (decodeNat r) (decodeNat c) || hits T (decodeNat r) (decodeNat c)) := by
  simp only [colOkRaw, firstFrame_delimit, afterFrame_delimit, entryRaw_eq hM, hits]
  rw [anyF_decode hT fun p q hp => hitRaw_eq r c hp]

private theorem rowOkRaw_eq {Mw Tw Rw r : List Bool} {M : List (List Bool)} {T : List (ℕ × ℕ)}
    {R : List ℕ} (hM : bitDecode Mw = some M) (hT : bitDecode Tw = some T)
    (hR : bitDecode Rw = some R) :
    rowOkRaw (delimit Mw ++ (delimit Tw ++ Rw)) r =
      R.all fun c => !entryB M (decodeNat r) c || hits T (decodeNat r) c := by
  simp only [rowOkRaw, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hR fun c k hc => by rw [colOkRaw_eq hM hT, Option.some.inj hc]]

/-- Appending a number `N` to a list `R` of numbers and dropping the first frame decodes as the
tail of `R ++ [N]`. -/
private theorem decode_shift {Rw : List Bool} {R : List ℕ} (hR : bitDecode Rw = some R)
    (Nw : List Bool) :
    bitDecode (α := List ℕ) (afterFrame (Rw ++ delimit Nw)) =
      some (R ++ [decodeNat Nw]).tail := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hR ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hR
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases bs with
  | nil =>
    have he : afterFrame (delimit Nw) = [] := by simpa using afterFrame_delimit Nw []
    simp [he, undelimitBlocks, undelimitBlocksAux]
  | cons b bs =>
    have he : ((b :: bs).map delimit).flatten ++ delimit Nw =
        delimit b ++ ((bs ++ [Nw]).map delimit).flatten := by
      simp
    rw [he, afterFrame_delimit, undelimitBlocks_flatten_delimit]
    simp

private theorem not_isEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have h : decodeNat (b :: p) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp [Nat.pos_of_ne_zero h]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MatrixDominationInstance} {W : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) : checkRaw x w = check i W := by
  obtain ⟨n, M, K⟩ := i
  obtain ⟨T, R⟩ := W
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hM, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hR⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [checkRaw, check]
  rw [frameCountEq_decode hM, allF_decode hM fun row a ha => frameCountEq_decode ha _,
    not_isEmpty_eq, frameLt_decode hT, allF_decode hT fun p q hp => posOkRaw_eq hM hp,
    frameCountEq_decode hR,
    all2_decode hR (decode_shift hR _) fun a b u v ha hb => by
      rw [Option.some.inj ha, Option.some.inj hb],
    allF_decode hR fun r u hr => by rw [rowOkRaw_eq hM hT hR, Option.some.inj hr], en, ek]
  have hle : (!decide (K < T.length)) = decide (T.length ≤ K) :=
    Bool.eq_iff_iff.mpr (by simp)
  simp [hle, List.length_tail]

private theorem verify_of_decode {x w : List Bool} {i : MatrixDominationInstance}
    {W : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    verify (x, w) = check i W := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MatrixDominationInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyEntryRaw {m r c : List Bool → List Bool} (hm : IsPolyTime m)
    (hr : IsPolyTime r) (hc : IsPolyTime c) : IsPolyTime fun s => entryRaw (m s) (r s) (c s) :=
  combine Bool.and (combine Bool.and (polyFrameLt hr hm) (polyFrameLt hc (polyFrameAt hr hm)))
    (polyHead (polyFrameAt hc (polyFrameAt hr hm)))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPos : IsPolyTime fun s => posOkRaw (firstFrame s) (afterFrame s) :=
    polyEntryRaw hF (hA.comp hF) (hA.comp hA)
  have hHit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hCol : IsPolyTime fun s => colOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyEntryRaw (hF.comp hF) ((hF.comp hA).comp hA) hA))
      (polyAnyF hHit (polyPack ((hF.comp hA).comp hA) hA) ((hF.comp hA).comp hF))
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hCol (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hF) hA))
      ((hF.comp hA).comp hA)
  have hN := hX.comp hF
  have hM := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hT := hW.comp hF
  have hR := hW.comp hA
  have h₁ := polyFrameCountEq hN hM
  have h₂ := polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hN hM
  have h₃ := polyNotB (hK.comp polyIsEmpty)
  have h₄ := polyNotB (polyFrameLt hK hT)
  have h₅ := polyAllF hPos hM hT
  have h₆ := polyFrameCountEq hN hR
  have h₇ := polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
    (polyNatLt (hA.comp hF) (hA.comp hA)) (polyConst []) hR
    ((polyAppend hR (hN.comp polyDelimit)).comp hA)
  have h₈ := polyAllF hRow (polyPack hM (polyPack hT hR)) hR
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MatrixDominationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- A list whose elements have encodings of at most `B` bits has an encoding of at most
`l.length * (2 * B + 1)` bits. -/
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- The matrix of a well-formed instance has `n²` entries, each read from at least one bit of an
encoding `x`. -/
private theorem mul_self_le_length {x : List Bool} {i : MatrixDominationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) : i.1 * i.1 ≤ x.length := by
  obtain ⟨n, M, K⟩ := i
  obtain ⟨hMn, hrows, -⟩ := hw
  dsimp only at hMn hrows
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Mp, Kp, rfl, hMp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have hsum := sum_le_of_decode (α := List Bool) List.length
    (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hMp
  have hrows' : M.map List.length = M.map fun _ => n := List.map_congr_left hrows
  rw [hrows', List.map_const', List.sum_replicate, smul_eq_mul, hMn] at hsum
  change n * n ≤ (delimit Np ++ (delimit Mp ++ Kp)).length
  simp only [List.length_append, length_delimit]
  omega

/-- **The certificate is short.** The certificate of a set of non-zero entries of a well-formed
instance has at most `16 (|x| + 1)²` bits on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : MatrixDominationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {C : Finset (ℕ × ℕ)}
    (hC : ∀ p ∈ C, Entry i p.1 p.2) :
    (bitEncode ((C.toList, List.range i.1) : Certificate)).length ≤ 16 * (x.length + 1) ^ 2 := by
  classical
  have hsq := mul_self_le_length hx hw
  have hn : i.1 ≤ x.length := (Nat.le_mul_self _).trans hsq
  have hlt : ∀ p ∈ C, p.1 < i.1 ∧ p.2 < i.1 := fun p hp => lt_of_entry hw (hC p hp)
  have hcard : C.card ≤ i.1 * i.1 := by
    have hsub : C ⊆ Finset.range i.1 ×ˢ Finset.range i.1 := fun p hp => by
      simpa [Finset.mem_product] using hlt p hp
    simpa [Finset.card_product] using Finset.card_le_card hsub
  have hT : (bitEncode C.toList).length ≤ C.toList.length * (2 * (4 * i.1 + 1) + 1) :=
    length_encode_list_le _ _ fun p hp => by
      have he := BinaryNatEncoding.bitEncode_pair_nat_length_le p
      have h₁ := Nat.size_le.mpr ((hlt p (Finset.mem_toList.mp hp)).1.trans Nat.lt_two_pow_self)
      have h₂ := Nat.size_le.mpr ((hlt p (Finset.mem_toList.mp hp)).2.trans Nat.lt_two_pow_self)
      omega
  have hR := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range i.1) i.1 (by simp) fun a ha => List.mem_range.mp ha
  rw [Finset.length_toList] at hT
  have hT' : C.card * (2 * (4 * i.1 + 1) + 1) ≤ x.length * (8 * x.length + 3) :=
    Nat.mul_le_mul (hcard.trans hsq) (by omega)
  have hR' : i.1 * (2 * i.1 + 1) ≤ 3 * x.length := by nlinarith
  change (delimit (bitEncode C.toList) ++ bitEncode (List.range i.1)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **MATRIX DOMINATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem matrixDomination_mem_NP :
    matrixDominationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MatrixDominationInstance) x with
  | none =>
    simp [matrixDominationDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [matrixDominationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, C, hCK, hC, hdom⟩
      refine ⟨bitEncode ((C.toList, List.range i.1) : Certificate), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hC
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hCK hC hdom
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some W =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MatrixDomination
