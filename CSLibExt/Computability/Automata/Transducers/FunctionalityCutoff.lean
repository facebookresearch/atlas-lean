/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.LetterTable
import Cslib.Foundations.Semantics.LTS.Execution
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-! # Berstel's bounded test for single-valued entries

Source: Berstel, *Transductions and Context-Free Languages*, electronic edition,
<http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>, IV.1, Theorem 1.2.
-/

@[expose] public section

namespace Cslib.Automata.LetterTransducer

open Finset

variable {Q A B : Type*}

private abbrev Label (A B : Type*) := A × List B × List B

private def paired (T : Table Q A B) : LTS (Q × Q) (Label A B) :=
  ⟨fun p l q => l.2.1 ∈ T.edge p.1 l.1 q.1 ∧ l.2.2 ∈ T.edge p.2 l.1 q.2⟩

private def leftOut (l : List (Label A B)) : List B := l.flatMap (fun x => x.2.1)
private def rightOut (l : List (Label A B)) : List B := l.flatMap (fun x => x.2.2)

private theorem paired_produces {T : Table Q A B} {p q : Q × Q} {l : List (Label A B)}
    (h : (paired T).MTr p l q) : T.Produces p.1 q.1 (l.map Prod.fst) (leftOut l) ∧
      T.Produces p.2 q.2 (l.map Prod.fst) (rightOut l) := by
  induction h with
  | refl => exact ⟨⟨[], .refl, rfl, rfl⟩, ⟨[], .refl, rfl, rfl⟩⟩
  | @stepL p a r l q htr hpath ih =>
    have htr' : a.2.1 ∈ T.edge p.1 a.1 r.1 ∧ a.2.2 ∈ T.edge p.2 a.1 r.2 := htr
    exact ⟨(T.produces_cons ..).2 ⟨r.1, _, _, htr'.1, ih.1, rfl⟩,
      (T.produces_cons ..).2 ⟨r.2, _, _, htr'.2, ih.2, rfl⟩⟩

private theorem exists_paired {T : Table Q A B} {p q : Q × Q} {w : List A} {x y : List B}
    (hx : T.Produces p.1 q.1 w x) (hy : T.Produces p.2 q.2 w y) :
    ∃ l : List (Label A B), (paired T).MTr p l q ∧ l.map Prod.fst = w ∧
      leftOut l = x ∧ rightOut l = y := by
  induction w generalizing p x y with
  | nil =>
    obtain ⟨hp, rfl⟩ := (T.produces_nil ..).1 hx
    obtain ⟨hp', rfl⟩ := (T.produces_nil ..).1 hy
    have hpq : p = q := Prod.ext hp hp'
    subst q
    exact ⟨[], .refl, rfl, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨r, u, z, hru, hrz, rfl⟩ := (T.produces_cons ..).1 hx
    obtain ⟨r', u', z', hru', hrz', rfl⟩ := (T.produces_cons ..).1 hy
    obtain ⟨l, hl, hi, ho, ho'⟩ := ih (p := (r, r')) hrz hrz'
    refine ⟨(a, u, u') :: l, .stepL ⟨hru, hru'⟩ hl, ?_, ?_, ?_⟩
    · exact congrArg (a :: ·) hi
    · exact congrArg (u ++ ·) ho
    · exact congrArg (u' ++ ·) ho'

private theorem splice_one {B : Type*} (a b c d e f g h : List B)
    (h₀ : a ++ d = e ++ h) (h₁ : a ++ b ++ d = e ++ f ++ h)
    (h₂ : a ++ c ++ d = e ++ g ++ h) :
    a ++ b ++ c ++ d = e ++ f ++ g ++ h := by
  rcases List.append_eq_append_iff.1 h₀ with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · have hb : b ++ z = z ++ f := (List.append_left_inj h).1
      ((List.append_right_inj a).1 (by simpa only [List.append_assoc] using h₁))
    have hc : c ++ z = z ++ g := (List.append_left_inj h).1
      ((List.append_right_inj a).1 (by simpa only [List.append_assoc] using h₂))
    calc a ++ b ++ c ++ (z ++ h) = a ++ (b ++ (c ++ z)) ++ h := by simp [List.append_assoc]
      _ = a ++ ((b ++ z) ++ g) ++ h := by rw [hc]; simp only [List.append_assoc]
      _ = (a ++ z) ++ f ++ g ++ h := by rw [hb]; simp only [List.append_assoc]
  · have hb : z ++ b = f ++ z := (List.append_left_inj d).1
      ((List.append_right_inj e).1 (by simpa only [List.append_assoc] using h₁))
    have hc : z ++ c = g ++ z := (List.append_left_inj d).1
      ((List.append_right_inj e).1 (by simpa only [List.append_assoc] using h₂))
    calc (e ++ z) ++ b ++ c ++ d = e ++ (z ++ b) ++ c ++ d := by simp [List.append_assoc]
      _ = e ++ f ++ g ++ (z ++ d) := by rw [hb]; simp only [List.append_assoc, hc]

private theorem three_ordered (s : Finset ℕ) (h : 2 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k := by
  let e := s.orderEmbOfFin rfl
  let i : Fin s.card := ⟨0, by omega⟩
  let j : Fin s.card := ⟨1, by omega⟩
  let k : Fin s.card := ⟨2, h⟩
  exact ⟨e i, s.orderEmbOfFin_mem _ _, e j, s.orderEmbOfFin_mem _ _,
    e k, s.orderEmbOfFin_mem _ _, e.strictMono (by change (0 : ℕ) < 1; decide),
    e.strictMono (by change (1 : ℕ) < 2; decide)⟩

private theorem interval_path {L P : Type*} {G : LTS P L} {p q : P} {l : List L} {ss : List P}
    (he : G.Execution p l q ss) {i j : ℕ} (hij : i ≤ j) (hj : j < ss.length) :
    G.MTr (ss[i]'(hij.trans_lt hj)) ((l.drop i).take (j - i)) (ss[j]'hj) := by
  have hd := he.drop i (hij.trans_lt hj)
  have hn : j - i < (ss.drop i).length := by rw [List.length_drop]; omega
  have h := (hd.take (j - i) hn).to_mTr
  simpa only [List.getElem_drop, Nat.add_sub_of_le hij, Nat.sub_add_cancel hij] using h

/-- Berstel's cutoff for a table with `m` states: `1 + 2m(m−1)` input letters.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2, pp. 85–86. -/
def cutoff (m : ℕ) : ℕ := 1 + 2 * m * (m - 1)

/-- If every entry is single-valued for inputs up to the cutoff, then
all entries are single-valued. A shortest conflict has no internal diagonal
pair and cannot repeat an off-diagonal pair three times.

Derived here using CSLib execution segments and cancellation of free words.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2, pp. 85–86. -/
theorem Table.entryFunctional_of_short [Fintype Q] (T : Table Q A B)
    (hshort : ∀ p q w v v', w.length ≤ cutoff (Fintype.card Q) →
      T.Produces p q w v → T.Produces p q w v' → v = v') : T.EntryFunctional := by
  classical
  by_contra h
  have hb : ∃ n : ℕ, ∃ p q : Q, ∃ l : List (Label A B),
      l.length = n ∧ (paired T).MTr (p, p) l (q, q) ∧ leftOut l ≠ rightOut l := by
    unfold Table.EntryFunctional at h
    push Not at h
    obtain ⟨p, q, w, x, y, hx, hy, hxy⟩ := h
    obtain ⟨l, hl, _, rfl, rfl⟩ := exists_paired (p := (p, p)) (q := (q, q)) hx hy
    exact ⟨l.length, p, q, l, rfl, hl, hxy⟩
  obtain ⟨p, q, l, hn, hl, hd⟩ := Nat.find_spec hb
  have smaller (r s : Q) (a : List (Label A B)) (ha : a.length < l.length)
      (hpath : (paired T).MTr (r, r) a (s, s)) : leftOut a = rightOut a := by
    by_contra hn'
    have : Nat.find hb ≤ a.length := Nat.find_min' hb ⟨r, s, a, rfl, hpath, hn'⟩
    omega
  have hlong : cutoff (Fintype.card Q) < l.length := by
    by_contra! hs
    obtain ⟨ha, hb'⟩ := paired_produces hl
    exact hd (hshort _ _ _ _ _ (by simpa using hs) ha hb')
  obtain ⟨ss, he⟩ := LTS.Execution.of_mTr hl
  have hlens := he.length
  let pos := Finset.Ioo (0 : ℕ) l.length
  let whereAt (i : ℕ) : Q × Q := ss[i]?.getD (p, p)
  have idx (i : ℕ) (hi : i < ss.length) : whereAt i = ss[i] := by simp [whereAt, hi]
  have off (i : ℕ) (hi : i ∈ pos) : whereAt i ∈ (Finset.univ : Finset Q).offDiag := by
    have hi' := Finset.mem_Ioo.1 hi
    have hi'' : i < ss.length := by omega
    rw [idx i hi'', Finset.mem_offDiag]
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    intro hdiag
    let v := ss[i]'hi''
    have hss : v = (v.1, v.1) := Prod.ext rfl hdiag.symm
    have h₁ : (paired T).MTr (p, p) (l.take i) v := (he.take i hi'').to_mTr
    have h₂ : (paired T).MTr v (l.drop i) (q, q) := (he.drop i hi'').to_mTr
    rw [hss] at h₁ h₂
    have e₁ := smaller p v.1 (l.take i) (by simp [Nat.min_eq_left hi'.2.le, hi'.2]) h₁
    have e₂ := smaller v.1 q (l.drop i) (by simp; omega) h₂
    apply hd
    rw [← List.take_append_drop i l]
    simp only [leftOut, rightOut, List.flatMap_append] at e₁ e₂ ⊢
    rw [e₁, e₂]
  have hcnt : ((Finset.univ : Finset Q).offDiag).card * 2 < pos.card := by
    have hmul (m : ℕ) : m * m - m = m * (m - 1) := by rw [Nat.mul_sub, Nat.mul_one]
    rw [Finset.offDiag_card, Finset.card_univ, hmul]
    change _ < (Finset.Ioo (0 : ℕ) l.length).card
    rw [Nat.card_Ioo]
    unfold cutoff at hlong
    rw [Nat.mul_comm (Fintype.card Q * (Fintype.card Q - 1)), ← Nat.mul_assoc]
    omega
  obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to off hcnt
  obtain ⟨i, hi, j, hj, k, hk, hij, hjk⟩ := three_ordered _ hv
  obtain ⟨hiP, hiV⟩ := mem_filter.1 hi
  obtain ⟨hjP, hjV⟩ := mem_filter.1 hj
  obtain ⟨hkP, hkV⟩ := mem_filter.1 hk
  have hil := (mem_Ioo.1 hiP).2
  have hjl := (mem_Ioo.1 hjP).2
  have hkl := (mem_Ioo.1 hkP).2
  have his : i < ss.length := by omega
  have hjs : j < ss.length := by omega
  have hks : k < ss.length := by omega
  rw [idx i his] at hiV
  rw [idx j hjs] at hjV
  rw [idx k hks] at hkV
  let P := l.take i
  let C := (l.drop i).take (j - i)
  let D := (l.drop j).take (k - j)
  let S := l.drop k
  have hp : (paired T).MTr (p, p) P v := hiV ▸ (he.take i his).to_mTr
  have hc : (paired T).MTr v C v := by
    have h := interval_path he hij.le hjs
    rwa [hiV, hjV] at h
  have hd' : (paired T).MTr v D v := by
    have h := interval_path he hjk.le hks
    rwa [hjV, hkV] at h
  have hs : (paired T).MTr v S (q, q) := hkV ▸ (he.drop k hks).to_mTr
  have plen : P.length = i := by simp [P, Nat.min_eq_left hil.le]
  have clen : C.length = j - i := by simp [C, Nat.min_eq_left (show j - i ≤ l.length - i by omega)]
  have dlen : D.length = k - j := by simp [D, Nat.min_eq_left (show k - j ≤ l.length - j by omega)]
  have slen : S.length = l.length - k := by simp [S]
  have e₀ := smaller p q (P ++ S) (by simp only [List.length_append, plen, slen]; omega)
    (LTS.MTr.comp _ hp hs)
  have e₁ := smaller p q (P ++ C ++ S)
    (by simp only [List.length_append, plen, clen, slen]; omega)
    (LTS.MTr.comp _ (LTS.MTr.comp _ hp hc) hs)
  have e₂ := smaller p q (P ++ D ++ S)
    (by simp only [List.length_append, plen, dlen, slen]; omega)
    (LTS.MTr.comp _ (LTS.MTr.comp _ hp hd') hs)
  have hdj : (l.drop i).drop (j - i) = l.drop j := by
    simp only [List.drop_drop, Nat.add_sub_of_le hij.le]
  have hdk : (l.drop j).drop (k - j) = S := by
    simp only [S, List.drop_drop, Nat.add_sub_of_le hjk.le]
  have hl₁ : l.drop i = C ++ l.drop j := by
    rw [← hdj]; exact (List.take_append_drop _ _).symm
  have hl₂ : l.drop j = D ++ S := by
    rw [← hdk]; exact (List.take_append_drop _ _).symm
  have hsplit : l = P ++ C ++ D ++ S := by
    calc l = P ++ l.drop i := (List.take_append_drop _ _).symm
      _ = P ++ C ++ D ++ S := by rw [hl₁, hl₂]; simp only [List.append_assoc]
  apply hd
  rw [hsplit]
  simp only [leftOut, rightOut, List.flatMap_append] at e₀ e₁ e₂ ⊢
  exact splice_one _ _ _ _ _ _ _ _ e₀ e₁ e₂

end Cslib.Automata.LetterTransducer
