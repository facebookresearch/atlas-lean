/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BETWEENNESS belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), BETWEENNESS; M. Opatrny,
"Total ordering problem" (1979).
-/
module

public import CSLibExt.Complexity.NPComplete.BetweennessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# BETWEENNESS belongs to NP

A certificate is a list `C` of pairs `(v, p)`, giving positions `p` to elements `v`. The check
`check i C` asks that every triple `(a, b, c)` of the instance has entries below `n` that are
pairwise distinct, that `C` gives each of `a`, `b`, `c` a position, and that every position `C`
gives `b` lies strictly between every position it gives `a` and every position it gives `c`.
Positions are only compared, and only the elements that occur in triples are listed, so the
certificate stays short when `n` is large. The positions need not be distinct, and an element may
be listed more than once.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance,
  whose ordering lists `0, …, n - 1` sorted by the position of the first pair of `C` for each
  element (`0` for an element without one); a well-formed feasible instance passes the
  certificate of an ordering, which lists each element of each triple at its index in the
  ordering and has at most `27 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `betweenness_mem_NP`: BETWEENNESS belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Betweenness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a position `p` for each pair `(v, p)` of an element `v`. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- `y` lies strictly between `x` and `z`. -/
private def between (x y z : ℕ) : Bool :=
  decide (x < y) && decide (y < z) || decide (z < y) && decide (y < x)

/-- A triple whose entries are below `n` and pairwise distinct. -/
private def tripleOk (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.1 < n) && decide (t.2.1 < n) && decide (t.2.2 < n) &&
    !decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2)

/-- The certificate gives the element `v` a position. -/
private def listed (C : Certificate) (v : ℕ) : Bool :=
  C.any fun p => decide (p.1 = v)

/-- Every position that `C` gives the middle element of `t` lies strictly between every position
it gives the first element and every position it gives the last. -/
private def ordered (C : Certificate) (t : ℕ × ℕ × ℕ) : Bool :=
  C.all fun p => !decide (p.1 = t.1) || C.all fun q => !decide (q.1 = t.2.1) ||
    C.all fun r => !decide (r.1 = t.2.2) || between p.2 q.2 r.2

/-- The check of one triple of an instance with `n` elements. -/
private def tripleCheck (n : ℕ) (C : Certificate) (t : ℕ × ℕ × ℕ) : Bool :=
  tripleOk n t && listed C t.1 && listed C t.2.1 && listed C t.2.2 && ordered C t

/-- The check of a certificate against a decoded instance. -/
private def check (i : BetweennessInstance) (C : Certificate) : Bool :=
  i.2.all (tripleCheck i.1 C)

/-- The position of `v`: that of the first pair of `C` for `v`, and `0` without one. -/
private def posOf (C : Certificate) (v : ℕ) : ℕ :=
  ((C.find? fun p => decide (p.1 = v)).map Prod.snd).getD 0

private theorem posOf_mem {C : Certificate} {v : ℕ} (h : listed C v = true) :
    (v, posOf C v) ∈ C := by
  cases hf : C.find? (fun p => decide (p.1 = v)) with
  | none =>
    obtain ⟨p, hp, hpv⟩ := List.any_eq_true.1 h
    exact absurd hpv (List.find?_eq_none.1 hf p hp)
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hqv : q.1 = v := by simpa using List.find?_some hf
    simp only [posOf, hf, Option.map_some, Option.getD_some]
    rw [← hqv]
    exact hq

/-- The numbers `0, …, n - 1` sorted by `pos`. -/
private def sortBy (pos : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).mergeSort fun a b => decide (pos a ≤ pos b)

private theorem sortBy_perm (pos : ℕ → ℕ) (n : ℕ) : (sortBy pos n).Perm (List.range n) :=
  List.mergeSort_perm _ _

/-- Sorting by `pos` puts an element of smaller `pos` first. -/
private theorem idxOf_lt_idxOf_sortBy {pos : ℕ → ℕ} {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : pos a < pos b) : (sortBy pos n).idxOf a < (sortBy pos n).idxOf b := by
  have hsorted : (sortBy pos n).Pairwise fun x y => decide (pos x ≤ pos y) = true :=
    List.pairwise_mergeSort (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at *; omega)
      (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hia : (sortBy pos n).idxOf a < (sortBy pos n).length := List.idxOf_lt_length_of_mem
    ((sortBy_perm pos n).mem_iff.2 (List.mem_range.2 ha))
  have hib : (sortBy pos n).idxOf b < (sortBy pos n).length := List.idxOf_lt_length_of_mem
    ((sortBy_perm pos n).mem_iff.2 (List.mem_range.2 hb))
  by_contra hle
  rcases (Nat.not_lt.1 hle).lt_or_eq with hlt | heq
  · have := List.pairwise_iff_getElem.1 hsorted _ _ hib hia hlt
    rw [List.getElem_idxOf hib, List.getElem_idxOf hia, decide_eq_true_eq] at this
    omega
  · have hab : b = a := by
      rw [← List.getElem_idxOf hib, ← List.getElem_idxOf hia]
      simp only [heq]
    subst hab
    omega

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : BetweennessInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ BetweennessFeasible i := by
  obtain ⟨n, T⟩ := i
  simp only [check, List.all_eq_true] at h
  have hok : ∀ t ∈ T, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 := by
    intro t ht
    have := h t ht
    simp only [tripleCheck, tripleOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    exact ⟨this.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2,
      this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2⟩
  refine ⟨hok, sortBy (posOf C) n, sortBy_perm _ _, fun t ht => ?_⟩
  have htc := h t ht
  simp only [tripleCheck, Bool.and_eq_true] at htc
  obtain ⟨⟨⟨⟨-, ha⟩, hb⟩, hc⟩, hord⟩ := htc
  have hbtw : between (posOf C t.1) (posOf C t.2.1) (posOf C t.2.2) = true := by
    simp only [ordered, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hord
    rcases hord _ (posOf_mem ha) with h₁ | h₁
    · exact absurd rfl h₁
    rcases h₁ _ (posOf_mem hb) with h₂ | h₂
    · exact absurd rfl h₂
    rcases h₂ _ (posOf_mem hc) with h₃ | h₃
    · exact absurd rfl h₃
    exact h₃
  obtain ⟨han, hbn, hcn, -⟩ := hok t ht
  simp only [between, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbtw
  rcases hbtw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨idxOf_lt_idxOf_sortBy han hbn h₁, idxOf_lt_idxOf_sortBy hbn hcn h₂⟩
  · exact Or.inr ⟨idxOf_lt_idxOf_sortBy hcn hbn h₁, idxOf_lt_idxOf_sortBy hbn han h₂⟩

/-- The certificate of an ordering: each element of each triple at its index in the ordering. -/
private def certificateOf (T : List (ℕ × ℕ × ℕ)) (ord : List ℕ) : Certificate :=
  T.flatMap fun t => [(t.1, ord.idxOf t.1), (t.2.1, ord.idxOf t.2.1), (t.2.2, ord.idxOf t.2.2)]

private theorem mem_certificateOf {T : List (ℕ × ℕ × ℕ)} {ord : List ℕ} {p : ℕ × ℕ}
    (hp : p ∈ certificateOf T ord) :
    p.2 = ord.idxOf p.1 ∧ ∃ t ∈ T, p.1 = t.1 ∨ p.1 = t.2.1 ∨ p.1 = t.2.2 := by
  simp only [certificateOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨t, ht, rfl | rfl | rfl⟩ := hp
  · exact ⟨rfl, t, ht, Or.inl rfl⟩
  · exact ⟨rfl, t, ht, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, t, ht, Or.inr (Or.inr rfl)⟩

/-- **Completeness.** A well-formed instance whose triples an ordering satisfies passes the
certificate of that ordering. -/
private theorem check_complete {i : BetweennessInstance} (hw : WellFormed i) {ord : List ℕ}
    (hord : ∀ t ∈ i.2, (ord.idxOf t.1 < ord.idxOf t.2.1 ∧ ord.idxOf t.2.1 < ord.idxOf t.2.2) ∨
      (ord.idxOf t.2.2 < ord.idxOf t.2.1 ∧ ord.idxOf t.2.1 < ord.idxOf t.1)) :
    check i (certificateOf i.2 ord) = true := by
  obtain ⟨n, T⟩ := i
  simp only [check, List.all_eq_true]
  intro t ht
  have hmem : ∀ v, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → (v, ord.idxOf v) ∈ certificateOf T ord := by
    intro v hv
    simp only [certificateOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨t, ht, ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp
  have hlisted : ∀ v, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → listed (certificateOf T ord) v = true :=
    fun v hv => List.any_eq_true.2 ⟨_, hmem v hv, by simp⟩
  obtain ⟨han, hbn, hcn, hab, hac, hbc⟩ := hw t ht
  simp only [tripleCheck, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, hlisted _ (Or.inl rfl)⟩, hlisted _ (Or.inr (Or.inl rfl))⟩,
    hlisted _ (Or.inr (Or.inr rfl))⟩, ?_⟩
  · simp [tripleOk, han, hbn, hcn, hab, hac, hbc]
  · simp only [ordered, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    intro p hp
    by_cases hpa : p.1 = t.1
    · refine Or.inr fun q hq => ?_
      by_cases hqb : q.1 = t.2.1
      · refine Or.inr fun r hr => ?_
        by_cases hrc : r.1 = t.2.2
        · right
          rw [(mem_certificateOf hp).1, (mem_certificateOf hq).1, (mem_certificateOf hr).1, hpa,
            hqb, hrc]
          simpa [between] using hord t ht
        · exact Or.inl hrc
      · exact Or.inl hqb
    · exact Or.inl hpa

/-! ### The check on raw bit strings -/

/-- The pair `p` is for the element `v`, read on `delimit v ++ p`. -/
private def keyRaw (v p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat v)

/-- `y` lies strictly between `x` and `z`, on binary payloads. -/
private def betweenRaw (x y z : List Bool) : Bool :=
  decide (decodeNat x < decodeNat y) && decide (decodeNat y < decodeNat z) ||
    decide (decodeNat z < decodeNat y) && decide (decodeNat y < decodeNat x)

/-- A triple `t` whose entries are below `N` and pairwise distinct, read on `delimit N ++ t`. -/
private def tripleOkRaw (N t : List Bool) : Bool :=
  decide (decodeNat (firstFrame t) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame t)) < decodeNat N) &&
    decide (decodeNat (afterFrame (afterFrame t)) < decodeNat N) &&
    !decide (decodeNat (firstFrame t) = decodeNat (firstFrame (afterFrame t))) &&
    !decide (decodeNat (firstFrame t) = decodeNat (afterFrame (afterFrame t))) &&
    !decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame (afterFrame t)))

/-- The innermost loop, read on `delimit (delimit c ++ delimit x ++ y) ++ r`: a pair `r` for `c`
has its position `z` with `y` strictly between `x` and `z`. -/
private def orderedRaw₃ (k r : List Bool) : Bool :=
  !keyRaw (firstFrame k) r ||
    betweenRaw (firstFrame (afterFrame k)) (afterFrame (afterFrame k)) (afterFrame r)

/-- The middle loop, read on `delimit (delimit W ++ delimit b ++ delimit c ++ x) ++ q`: a pair `q`
for `b` with position `y` passes the innermost loop over the certificate `W`. -/
private def orderedRaw₂ (k q : List Bool) : Bool :=
  !keyRaw (firstFrame (afterFrame k)) q ||
    allF orderedRaw₃ (delimit (firstFrame (afterFrame (afterFrame k))) ++
      (delimit (afterFrame (afterFrame (afterFrame k))) ++ afterFrame q)) (firstFrame k)

/-- The outer loop, read on `delimit (delimit W ++ t) ++ p`: a pair `p` for the first element of
the triple `t`, with position `x`, passes the middle loop over the certificate `W`. -/
private def orderedRaw₁ (k p : List Bool) : Bool :=
  !keyRaw (firstFrame (afterFrame k)) p ||
    allF orderedRaw₂ (delimit (firstFrame k) ++
      (delimit (firstFrame (afterFrame (afterFrame k))) ++
        (delimit (afterFrame (afterFrame (afterFrame k))) ++ afterFrame p))) (firstFrame k)

/-- A triple `t`, read on `delimit (delimit N ++ W) ++ t`. -/
private def tripleCheckRaw (k t : List Bool) : Bool :=
  tripleOkRaw (firstFrame k) t && anyF keyRaw (firstFrame t) (afterFrame k) &&
    anyF keyRaw (firstFrame (afterFrame t)) (afterFrame k) &&
    anyF keyRaw (afterFrame (afterFrame t)) (afterFrame k) &&
    allF orderedRaw₁ (delimit (afterFrame k) ++ t) (afterFrame k)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF tripleCheckRaw (delimit (firstFrame x) ++ w) (afterFrame x)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BetweennessInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem keyRaw_eq (v p : List Bool) {e : ℕ × ℕ} (hp : bitDecode p = some e) :
    keyRaw v p = decide (e.1 = decodeNat v) := by
  obtain ⟨hp₁, -⟩ := decode_pair_fields hp
  simp only [keyRaw, decodeNat_eq_of_decode hp₁]

private theorem anyF_keyRaw_eq (v W : List Bool) {C : Certificate} (hW : bitDecode W = some C) :
    anyF keyRaw v W = listed C (decodeNat v) :=
  anyF_decode hW fun p _ hp => keyRaw_eq v p hp

private theorem orderedRaw₃_eq (c x y r : List Bool) {e : ℕ × ℕ} (hr : bitDecode r = some e) :
    orderedRaw₃ (delimit c ++ (delimit x ++ y)) r =
      (!decide (e.1 = decodeNat c) || between (decodeNat x) (decodeNat y) e.2) := by
  obtain ⟨-, hr₂⟩ := decode_pair_fields hr
  simp only [orderedRaw₃, firstFrame_delimit, afterFrame_delimit, keyRaw_eq c r hr, betweenRaw,
    between, decodeNat_eq_of_decode hr₂]

private theorem orderedRaw₂_eq (W b c x q : List Bool) {C : Certificate} {e : ℕ × ℕ}
    (hW : bitDecode W = some C) (hq : bitDecode q = some e) :
    orderedRaw₂ (delimit W ++ (delimit b ++ (delimit c ++ x))) q =
      (!decide (e.1 = decodeNat b) || C.all fun r =>
        !decide (r.1 = decodeNat c) || between (decodeNat x) e.2 r.2) := by
  obtain ⟨-, hq₂⟩ := decode_pair_fields hq
  simp only [orderedRaw₂, firstFrame_delimit, afterFrame_delimit, keyRaw_eq b q hq]
  rw [allF_decode hW (fun r f hr => by rw [orderedRaw₃_eq c x _ r hr]),
    decodeNat_eq_of_decode hq₂]

private theorem orderedRaw₁_eq (W t p : List Bool) {C : Certificate} {tr : ℕ × ℕ × ℕ}
    {e : ℕ × ℕ} (hW : bitDecode W = some C) (ht : bitDecode t = some tr)
    (hp : bitDecode p = some e) :
    orderedRaw₁ (delimit W ++ t) p =
      (!decide (e.1 = tr.1) || C.all fun q => !decide (q.1 = tr.2.1) ||
        C.all fun r => !decide (r.1 = tr.2.2) || between e.2 q.2 r.2) := by
  obtain ⟨ht₁, ht₂⟩ := decode_pair_fields ht
  obtain ⟨ht₂₁, ht₂₂⟩ := decode_pair_fields ht₂
  obtain ⟨-, hp₂⟩ := decode_pair_fields hp
  simp only [orderedRaw₁, firstFrame_delimit, afterFrame_delimit, keyRaw_eq _ p hp,
    decodeNat_eq_of_decode ht₁]
  rw [allF_decode hW (fun q f hq => by rw [orderedRaw₂_eq W _ _ _ q hW hq]),
    decodeNat_eq_of_decode ht₂₁, decodeNat_eq_of_decode ht₂₂, decodeNat_eq_of_decode hp₂]

private theorem tripleCheckRaw_eq (N W t : List Bool) {C : Certificate} {tr : ℕ × ℕ × ℕ}
    (hW : bitDecode W = some C) (ht : bitDecode t = some tr) :
    tripleCheckRaw (delimit N ++ W) t = tripleCheck (decodeNat N) C tr := by
  obtain ⟨ht₁, ht₂⟩ := decode_pair_fields ht
  obtain ⟨ht₂₁, ht₂₂⟩ := decode_pair_fields ht₂
  simp only [tripleCheckRaw, tripleCheck, tripleOkRaw, tripleOk, firstFrame_delimit,
    afterFrame_delimit, anyF_keyRaw_eq _ W hW, decodeNat_eq_of_decode ht₁,
    decodeNat_eq_of_decode ht₂₁, decodeNat_eq_of_decode ht₂₂]
  rw [allF_decode hW (fun p e hp => orderedRaw₁_eq W t p hW ht hp)]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : BetweennessInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨n, T⟩ := i
  obtain ⟨hN, hT⟩ := decode_pair_fields hx
  simp only [checkRaw, check]
  rw [allF_decode hT (fun t tr ht => tripleCheckRaw_eq _ w t hw ht), decodeNat_eq_of_decode hN]

private theorem verify_of_decode {x w : List Bool} {i : BetweennessInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := BetweennessInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyKeyRaw {v p : List Bool → List Bool} (hv : IsPolyTime v) (hp : IsPolyTime p) :
    IsPolyTime fun s => keyRaw (v s) (p s) :=
  polyNatEq (hp.comp polyFirstFrame) hv

private theorem polyBetweenRaw {x y z : List Bool → List Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (hz : IsPolyTime z) : IsPolyTime fun s => betweenRaw (x s) (y s) (z s) :=
  combine Bool.or (combine Bool.and (polyNatLt hx hy) (polyNatLt hy hz))
    (combine Bool.and (polyNatLt hz hy) (polyNatLt hy hx))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- In each loop step `s`, the context is `firstFrame s` and the frame is `afterFrame s`.
  have hK₁ := hF.comp hA
  have hK₂ := hK₁.comp hA
  have h₃ : IsPolyTime fun s => orderedRaw₃ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyKeyRaw (hF.comp hF) hA))
      (polyBetweenRaw (hK₁.comp hF) (hK₁.comp hA) (hA.comp hA))
  have h₂ : IsPolyTime fun s => orderedRaw₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyKeyRaw (hK₁.comp hF) hA))
      (polyAllF h₃ (polyPack (hK₂.comp hF) (polyPack (hK₂.comp hA) (hA.comp hA))) (hF.comp hF))
  have h₁ : IsPolyTime fun s => orderedRaw₁ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyKeyRaw (hK₁.comp hF) hA))
      (polyAllF h₂ (polyPack (hF.comp hF) (polyPack (hK₂.comp hF)
        (polyPack (hK₂.comp hA) (hA.comp hA)))) (hF.comp hF))
  have ha := hA.comp hF
  have hb := (hA.comp hA).comp hF
  have hc := (hA.comp hA).comp hA
  have hN := hF.comp hF
  have hok : IsPolyTime fun s => tripleOkRaw (firstFrame (firstFrame s)) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt ha hN) (polyNatLt hb hN)) (polyNatLt hc hN)) (polyNotB (polyNatEq ha hb)))
      (polyNotB (polyNatEq ha hc))) (polyNotB (polyNatEq hb hc))
  have hKey : IsPolyTime fun s => keyRaw (firstFrame s) (afterFrame s) := polyKeyRaw hF hA
  have hT : IsPolyTime fun s => tripleCheckRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hok
      (polyAnyF hKey ha hK₁)) (polyAnyF hKey hb hK₁)) (polyAnyF hKey hc hK₁))
      (polyAllF h₁ (polyPack hK₁ hA) hK₁)
  exact polyAllF hT (polyPack (hX.comp hF) hW) (hX.comp hA)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable BetweennessInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_certificateOf (T : List (ℕ × ℕ × ℕ)) (ord : List ℕ) :
    (certificateOf T ord).length = 3 * T.length := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem length_encode_pairs_le (C : Certificate) (a b : ℕ)
    (h : ∀ p ∈ C, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode C).length ≤ C.length * (4 * a + 2 * b + 3) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p C ih =>
    have hp := h p (by simp)
    have hC := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** The certificate of an ordering of the elements of a well-formed
instance is at most `27 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : BetweennessInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {ord : List ℕ}
    (hperm : ord.Perm (List.range i.1)) :
    (bitEncode (certificateOf i.2 ord)).length ≤ 27 * (x.length + 1) ^ 2 := by
  obtain ⟨n, T⟩ := i
  obtain ⟨Np, Tp, rfl, hNp, hTp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  have hT : T.length ≤ Tp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hTp
  dsimp only at hw hperm ⊢
  have hsize : ∀ p ∈ certificateOf T ord, p.1.size ≤ n.size ∧ p.2.size ≤ n.size := by
    intro p hp
    obtain ⟨hp₂, t, ht, hv⟩ := mem_certificateOf hp
    obtain ⟨han, hbn, hcn, -⟩ := hw t ht
    have hvn : p.1 < n := by
      rcases hv with h | h | h <;> rw [h] <;> assumption
    have hidx : ord.idxOf p.1 < n := by
      have := List.idxOf_lt_length_of_mem (hperm.mem_iff.2 (List.mem_range.2 hvn))
      rwa [hperm.length_eq, List.length_range] at this
    exact ⟨Nat.size_le_size hvn.le, hp₂ ▸ Nat.size_le_size hidx.le⟩
  have hl := length_encode_pairs_le _ _ _ hsize
  have hsn := size_decodeNat_le Np
  rw [en] at hsn
  rw [length_certificateOf] at hl
  simp only [List.length_append, length_delimit]
  have h₁ : 3 * T.length * (4 * n.size + 2 * n.size + 3) ≤
      3 * Tp.length * (6 * (Np.length + 1) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **BETWEENNESS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem betweenness_mem_NP :
    betweennessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 27 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BetweennessInstance) x with
  | none =>
    simp [betweennessDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [betweennessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ord, hperm, hord⟩
      refine ⟨bitEncode (certificateOf i.2 ord), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw hperm
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hord
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.Betweenness
