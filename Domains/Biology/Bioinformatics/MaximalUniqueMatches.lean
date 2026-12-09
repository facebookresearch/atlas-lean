/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.MaximalMatches
public import Mathlib.Data.PNat.Basic

/-!
# Maximal unique matches

We specialize `IsMaximalMatch` to the three MUMmer reporting modes, at a positive length
threshold. Positions are zero-based. For strict MUMs one can exchange reference and query,
so their number is bounded by the length of the shorter text. In contrast, for any positive
threshold `L`, repeating a shared word of length at least `L` between different flanking letters
produces a MEM for every pair of copies.

Sources: A. L. Delcher et al., *Alignment of whole genomes* (1999); G. Marçais et al.,
*MUMmer4: A fast and versatile genome alignment system* (2018), Design and implementation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.MaximalUniqueMatches

open Cslib.Bioinformatics.Alignment.MaximalMatches

variable {α : Type*}

/-- An exact match consists of two equal, in-bounds, nonempty windows of length `k`
starting at `i` and `j` (Marçais et al., 2018; zero-based positions). -/
def IsExactMatch (R Q : List α) (i j k : ℕ) : Prop :=
  0 < k ∧ i + k ≤ R.length ∧ j + k ≤ Q.length ∧ (R.drop i).take k = (Q.drop j).take k

/-- For an in-bounds exact match, the left end is at a text boundary or the preceding letters
differ (Marçais et al., 2018). -/
def LeftMaximal (R Q : List α) (i j : ℕ) : Prop :=
  i = 0 ∨ j = 0 ∨ R[i - 1]? ≠ Q[j - 1]?

/-- For an in-bounds exact match, the right end is at a text boundary or the following letters
differ (Marçais et al., 2018). -/
def RightMaximal (R Q : List α) (i j k : ℕ) : Prop :=
  i + k = R.length ∨ j + k = Q.length ∨ R[i + k]? ≠ Q[j + k]?

section MatchModes

variable [DecidableEq α]

/-- A MEM at positive threshold `L` is a maximal exact match of length at least `L`,
without an occurrence restriction (Marçais et al., 2018). -/
abbrev IsMEM (R Q : List α) (L : ℕ+) (i j k : ℕ) : Prop :=
  IsMaximalMatch [] R Q L i j k

/-- A reference-unique MUM is a MEM whose matched word occurs at exactly one starting
position in `R` (MUMmer4 default; Marçais et al., 2018). -/
abbrev IsMUM (R Q : List α) (L : ℕ+) (i j k : ℕ) : Prop :=
  IsMaximalMatch [R] R Q L i j k

/-- A strict MUM is a MEM whose matched word occurs at exactly one starting position in each
of `R` and `Q` (Delcher et al., 1999; Marçais et al., 2018). -/
abbrev IsStrictMUM (R Q : List α) (L : ℕ+) (i j k : ℕ) : Prop :=
  IsMaximalMatch [R, Q] R Q L i j k

/-- A MEM is exactly a match meeting both maximality tests and the length threshold
(Marçais et al., 2018). -/
theorem isMEM_iff (R Q : List α) (L : ℕ+) (i j k : ℕ) :
    IsMEM R Q L i j k ↔ IsExactMatch R Q i j k ∧ LeftMaximal R Q i j ∧
      RightMaximal R Q i j k ∧ (L : ℕ) ≤ k := by
  simp [IsMEM, IsMaximalMatch, IsExactMatch, LeftMaximal, RightMaximal, and_assoc]

/-- Two reference-unique MUMs at the same query position agree in reference position and
length (Marçais et al., 2018, reference-unique convention). -/
theorem IsMUM.eq_of_query_start {R Q : List α} {L : ℕ+} {i i' j k k' : ℕ}
    (h : IsMUM R Q L i j k) (h' : IsMUM R Q L i' j k') : i = i' ∧ k = k' :=
  eq_and_eq_of_isMaximalMatch (by simp) h h'

/-- Two strict MUMs at the same query position agree in reference position and length
(Delcher et al., 1999, two-text uniqueness convention). -/
theorem IsStrictMUM.eq_of_query_start {R Q : List α} {L : ℕ+} {i i' j k k' : ℕ}
    (h : IsStrictMUM R Q L i j k) (h' : IsStrictMUM R Q L i' j k') : i = i' ∧ k = k' :=
  eq_and_eq_of_isMaximalMatch (by simp) h h'

/-- The number of reference-unique MUM triples is at most the query length
(Marçais et al., 2018, reference-unique convention). -/
theorem encard_mums_le (R Q : List α) (L : ℕ+) :
    {t : ℕ × ℕ × ℕ | IsMUM R Q L t.1 t.2.1 t.2.2}.encard ≤ Q.length :=
  encard_isMaximalMatch_le (U := [R]) (by simp) Q L

/-- Exchanging the two texts and their starts preserves a strict MUM (Delcher et al., 1999,
two-text uniqueness convention). -/
theorem IsStrictMUM.swap {R Q : List α} {L : ℕ+} {i j k : ℕ}
    (h : IsStrictMUM R Q L i j k) : IsStrictMUM Q R L j i k := by
  obtain ⟨hk, hi, hj, hw, hl, hr, hL, hu⟩ := h
  refine ⟨hk, hj, hi, hw.symm, ?_, ?_, hL, ?_⟩
  · rcases hl with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases hr with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · intro T hT
    rw [← hw]
    exact hu T (by simpa [or_comm] using hT)

/-- The number of strict MUM triples is bounded by the shorter text length (Delcher et al.,
1999, two-text uniqueness convention). -/
theorem encard_strictMums_le_min (R Q : List α) (L : ℕ+) :
    {t : ℕ × ℕ × ℕ | IsStrictMUM R Q L t.1 t.2.1 t.2.2}.encard ≤ ↑(min R.length Q.length) := by
  let S (r q : List α) := {t : ℕ × ℕ × ℕ | IsStrictMUM r q L t.1 t.2.1 t.2.2}
  have bound (r q : List α) : (S r q).encard ≤ q.length :=
    encard_isMaximalMatch_le (U := [r, q]) (by simp) q L
  rcases le_total R.length Q.length with h | h
  · rw [min_eq_left h]
    let f (t : ℕ × ℕ × ℕ) := (t.2.1, t.1, t.2.2)
    have hf : Function.Injective f := fun x y he => congrArg f he
    have hs : f '' S R Q ⊆ S Q R := by
      rintro _ ⟨⟨i, j, k⟩, ht, rfl⟩
      exact IsStrictMUM.swap ht
    calc (S R Q).encard = (f '' S R Q).encard := hf.injOn.encard_image.symm
      _ ≤ (S Q R).encard := Set.encard_le_encard hs
      _ ≤ R.length := bound Q R
  · rw [min_eq_right h]
    exact bound R Q

end MatchModes

/-- `p` copies of a word `w`, each preceded and followed by the same delimiter `d`.
Block construction for the repetitive MEM example of Marçais et al.'s matching convention. -/
def framedRepeats (d : α) (w : List α) (p : ℕ) : List α :=
  (List.replicate p (d :: (w ++ [d]))).flatten

/-- The length of `p` framed copies is `p * (w.length + 2)`, counting both delimiters
in each copy. -/
theorem length_framedRepeats (d : α) (w : List α) (p : ℕ) :
    (framedRepeats d w p).length = p * (w.length + 2) := by
  induction p with
  | zero => simp [framedRepeats]
  | succ p ih =>
    unfold framedRepeats at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

private theorem framedRepeats_split (d : α) (w : List α) {p s : ℕ} (hs : s < p) :
    framedRepeats d w p = framedRepeats d w s ++
      d :: (w ++ d :: framedRepeats d w (p - (s + 1))) := by
  conv_lhs => rw [show p = s + ((p - (s + 1)) + 1) by omega]
  simp [framedRepeats, List.replicate_add, List.replicate_succ, List.append_assoc]

private theorem framed_window (u w v : List α) (d : α) :
    let X := u ++ d :: (w ++ d :: v)
    (X.drop (u.length + 1)).take w.length = w ∧ X[u.length]? = some d ∧
      X[u.length + 1 + w.length]? = some d := by
  dsimp only
  let X := u ++ d :: (w ++ d :: v)
  have h₀ : X.drop u.length = d :: (w ++ d :: v) := by simp [X]
  have h₁ : X.drop (u.length + 1) = w ++ d :: v := by rw [← List.drop_drop, h₀]; rfl
  refine ⟨?_, ?_, ?_⟩
  · change ((X.drop (u.length + 1)).take w.length) = w
    simp [h₁]
  · simp
  · change X[u.length + 1 + w.length]? = some d
    rw [← List.getElem?_drop, h₁]
    simp

variable [DecidableEq α]

private theorem framed_mem (a b : α) (hab : a ≠ b) (r q w r' q' : List α) (L : ℕ+)
    (hw : (L : ℕ) ≤ w.length) :
    IsMEM (r ++ a :: (w ++ a :: r')) (q ++ b :: (w ++ b :: q')) L
      (r.length + 1) (q.length + 1) w.length := by
  obtain ⟨hrw, hrl, hrr⟩ := framed_window r w r' a
  obtain ⟨hqw, hql, hqr⟩ := framed_window q w q' b
  refine (isMEM_iff ..).2 ⟨⟨lt_of_lt_of_le L.property hw, ?_, ?_, hrw.trans hqw.symm⟩,
    Or.inr (Or.inr ?_), Or.inr (Or.inr ?_), hw⟩
  · simp; omega
  · simp; omega
  · simpa only [Nat.add_sub_cancel, hrl, hql, ne_eq, Option.some_inj] using hab
  · simpa only [hrr, hqr, ne_eq, Option.some_inj] using hab

/-- When `a ≠ b` and `w` meets the positive threshold, the `s`-th `a`-framed copy and
`t`-th `b`-framed copy give a MEM of length `w.length` (Marçais et al., 2018, MEM convention). -/
theorem isMEM_framedRepeats {a b : α} (hab : a ≠ b) (w : List α) (L : ℕ+)
    (hw : (L : ℕ) ≤ w.length) {s t p q : ℕ} (hs : s < p) (ht : t < q) :
    IsMEM (framedRepeats a w p) (framedRepeats b w q) L
      (s * (w.length + 2) + 1) (t * (w.length + 2) + 1) w.length := by
  rw [framedRepeats_split a w hs, framedRepeats_split b w ht]
  simpa only [length_framedRepeats] using
    framed_mem a b hab (framedRepeats a w s) (framedRepeats b w t) w
      (framedRepeats a w (p - (s + 1))) (framedRepeats b w (q - (t + 1))) L hw

/-- For distinct delimiters and a common word of length at least `L`, `p` framed copies in
the reference and `q` in the query yield at least `p * q` MEMs at threshold `L`
(Marçais et al., 2018, MEM convention). -/
theorem mul_le_encard_mems_framedRepeats {a b : α} (hab : a ≠ b) (w : List α) (L : ℕ+)
    (hw : (L : ℕ) ≤ w.length) (p q : ℕ) :
    ↑(p * q) ≤ {t : ℕ × ℕ × ℕ | IsMEM (framedRepeats a w p) (framedRepeats b w q) L
      t.1 t.2.1 t.2.2}.encard := by
  let start (s : ℕ) := s * (w.length + 2) + 1
  let f (st : ℕ × ℕ) := (start st.1, start st.2, w.length)
  have inc : StrictMono start := fun _ _ h =>
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (by omega)) 1
  have inj : Function.Injective f := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    exact Prod.ext (inc.injective (congrArg Prod.fst h))
      (inc.injective (congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) h))
  let pairs := Finset.range p ×ˢ Finset.range q
  calc ↑(p * q) = (pairs : Set (ℕ × ℕ)).encard := by
         simp only [Set.encard_coe_eq_coe_finsetCard, pairs, Finset.card_product, Finset.card_range]
    _ = (f '' (pairs : Set (ℕ × ℕ))).encard := inj.injOn.encard_image.symm
    _ ≤ _ := by
      apply Set.encard_le_encard
      rintro _ ⟨⟨s, t⟩, hst, rfl⟩
      obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
      exact isMEM_framedRepeats hab w L hw (Finset.mem_range.mp hs) (Finset.mem_range.mp ht)

end Domains.Biology.Bioinformatics.MaximalUniqueMatches
