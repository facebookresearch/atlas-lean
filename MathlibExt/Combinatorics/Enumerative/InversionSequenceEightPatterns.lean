/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import all MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Eight forbidden triples in inversion sequences

Removing 010 from the nine-pattern class allows one new kind of ending: a singleton
maximum of a weakly increasing prefix is followed by a larger value and then repeated.
The prefix avoids three equal entries as well. Counting the new endings gives the
difference of the two generating functions; the proved nine-pattern identity supplies the
square-root branch for the final substitution.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 21, p. 97, <https://math.colgate.edu/~integers/y76/y76.pdf#page=97>.
-/

namespace MetaMathlibExt
namespace EightPatternEndings

open Finset PowerSeries invSeqAvoidGF_nine_patterns

private abbrev eight : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}

-- All triples allowed by the nine-pattern class, plus precisely 010.
private lemma eight_triple (x y z : ℕ) :
    (∀ p ∈ eight, ¬ InvSeqPatternSameOrder x y z p) ↔ x ≤ y ∧ (x < z ∨ x = z ∧ x < y) := by
  simp only [eight, Set.forall_mem_insert, Set.forall_mem_singleton, invSeqPatternSameOrder_iff]
  simp; omega

private lemma eight_avoid {n} (f : Fin n → ℕ) : (∀ p ∈ eight, ¬ InvSeqContainsPattern f p) ↔
    ∀ i j k : Fin n, i < j → j < k → f i ≤ f j ∧ (f i < f k ∨ f i = f k ∧ f i < f j) := by
  simp only [invSeqContainsPattern_iff_exists_indices]; constructor
  · intro h i j k ij jk; exact (eight_triple ..).mp fun p hp same => h p hp ⟨i, j, k, ij, jk, same⟩
  · rintro h p hp ⟨i, j, k, ij, jk, same⟩; exact (eight_triple ..).mpr (h i j k ij jk) p hp same

private def Up (a b c : ℕ) := a ≤ b ∧ (a < c ∨ a = c ∧ a < b)
private abbrev good8 (n : ℕ) (g : ℕ → ℕ) := (∀ i < n, g i ≤ i) ∧
  ∀ i j k, i < j → j < k → k < n → Up (g i) (g j) (g k)
private abbrev good9 (n : ℕ) (g : ℕ → ℕ) := (∀ i < n, g i ≤ i) ∧
  ∀ i j k, i < j → j < k → k < n → g i < g k ∧ g i ≤ g j
private abbrev regular (L : ℕ) (g : ℕ → ℕ) := (∀ i < L, g i ≤ i) ∧
  (∀ i, i + 1 < L → g i ≤ g (i + 1)) ∧ (∀ i, i + 2 < L → g i < g (i + 2))

private lemma prefix_mono {L : ℕ} {g : ℕ → ℕ} (m : ∀ i, i + 1 < L → g i ≤ g (i + 1))
    {i j : ℕ} (le : i ≤ j) (lt : j < L) : g i ≤ g j := by
  have h : MonotoneOn g (Set.Iio L) :=
    monotoneOn_of_le_succ Set.ordConnected_Iio (fun a _ _ ha => m a ha)
  exact h (le.trans_lt lt) lt le

-- Before the last entry the sequence is weakly increasing and forbids runs of
-- three equal values. If the last entry does not meet the nine-pattern bound,
-- it must return to the value two places back without making a triple repeat.
private lemma extra_iff (n : ℕ) (g : ℕ → ℕ) : good8 (n + 3) g ↔ good9 (n + 3) g ∨
    regular (n + 1) g ∧ (∀ i < n, g i < g n) ∧
      g n < g (n + 1) ∧ g (n + 1) ≤ n + 1 ∧ g (n + 2) = g n := by
  constructor
  · rintro ⟨bound, tri⟩
    have mon (i) (hi : i + 1 < n + 2) : g i ≤ g (i + 1) :=
      (tri i (i + 1) (i + 2) (by omega) (by omega) (by omega)).1
    have step (i) (hi : i + 2 < n + 2) : g i < g (i + 2) := by
      have u := (tri i (i + 1) (i + 2) (by omega) (by omega) (by omega)).2
      have le : g (i + 1) ≤ g (i + 2) := mon (i + 1) (by omega); omega
    have last := tri n (n + 1) (n + 2) (by omega) (by omega) (by omega)
    by_cases lt : g n < g (n + 2)
    · exact .inl ((local_iff (n + 2) g).mpr
        ⟨⟨fun i hi => bound i (by omega), mon, step⟩, by simpa using lt, bound _ (by omega)⟩)
    · obtain eq := last.2.resolve_left lt
      refine .inr ⟨⟨fun i hi => bound _ (by omega), fun i hi => mon i (by omega),
        fun i hi => step i (by omega)⟩, ?_, eq.2, bound _ (by omega), eq.1.symm⟩
      intro i hi; have le := prefix_mono mon hi.le (by omega : n < n + 2)
      have u := (tri i n (n + 2) hi (by omega) (by omega)).2; omega
  · rintro (⟨bound, tri⟩ | ⟨⟨bound, mon, step⟩, single, last, bl, eqn⟩)
    · exact ⟨bound, fun i j k a b c => ⟨(tri i j k a b c).2, .inl (tri i j k a b c).1⟩⟩
    · have mono {i j} (le : i ≤ j) (hi : j ≤ n) : g i ≤ g j := prefix_mono mon le (by omega)
      have bound' (i) (hi : i < n + 3) : g i ≤ i := by
        rcases (by omega : i < n + 1 ∨ i = n + 1 ∨ i = n + 2) with h | rfl | rfl
        · exact bound i h
        · exact bl
        · have := bound n (by omega); omega
      refine ⟨bound', ?_⟩; intro i j k ij jk kn
      have il : i ≤ n := by omega
      have first : g i ≤ g j := by
        rcases (by omega : j ≤ n ∨ j = n + 1) with h | rfl
        · exact mono ij.le h
        · exact (mono il le_rfl).trans last.le
      refine ⟨first, ?_⟩
      rcases (by omega : k ≤ n ∨ k = n + 1 ∨ k = n + 2) with h | rfl | rfl
      · exact .inl ((mono (j := k - 2) (by omega) (by omega)).trans_lt
          (by simpa [show k - 2 + 2 = k by omega] using step (k - 2) (by omega)))
      · exact .inl ((mono il le_rfl).trans_lt last)
      · rcases lt_or_eq_of_le il with lt | rfl
        · exact .inl (eqn ▸ single i lt)
        · have jj : j = i + 1 := by omega
          rw [jj]; exact .inr ⟨eqn.symm, last⟩

private def revWord (L : ℕ) (g : ℕ → ℕ) := (List.ofFn fun i : Fin L => g i.val).reverse

private lemma rev_len (L g) : (revWord L g).length = L := by simp [revWord]

private lemma rev_succ (L g) : revWord (L + 1) g = g L :: revWord L g := by
  simp only [revWord, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_cons,
    List.reverse_nil, List.nil_append, Fin.val_castSucc, Fin.val_last, List.singleton_append]

private lemma rev_valid (L : ℕ) (g : ℕ → ℕ) : revWord L g ∈ V L ↔ regular L g := by
  have atIdx (j) (hj : j < (revWord L g).length) : (revWord L g)[j] = g (L - 1 - j) := by
    simp [revWord, List.getElem_reverse]
  simp only [mem_V, validR_iff, rev_len, true_and, atIdx]
  constructor
  · rintro ⟨bd, mon, step⟩; refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := bd (L - 1 - i) (by omega); rw [show L - 1 - (L - 1 - i) = i by omega] at this; omega
    · have := mon (L - 2 - i) (by omega)
      rwa [show L - 1 - (L - 2 - i + 1) = i by omega,
        show L - 1 - (L - 2 - i) = i + 1 by omega] at this
    · have := step (L - 3 - i) (by omega)
      rwa [show L - 1 - (L - 3 - i + 2) = i by omega,
        show L - 1 - (L - 3 - i) = i + 2 by omega] at this
  · rintro ⟨bd, mon, step⟩; refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := bd (L - 1 - i) (by omega); omega
    · have := mon (L - 1 - (i + 1)) (by omega)
      rwa [show L - 1 - (i + 1) + 1 = L - 1 - i by omega] at this
    · have := step (L - 1 - (i + 2)) (by omega)
      rwa [show L - 1 - (i + 2) + 2 = L - 1 - i by omega] at this

private abbrev fresh (r : List ℕ) := lo r = r.headD 0

private lemma rev_fresh {n g} (hr : regular (n + 1) g) :
    fresh (revWord (n + 1) g) ↔ ∀ i < n, g i < g n := by
  cases n with
  | zero => simp [revWord, lo, fresh]
  | succ n =>
    have bound := hr.2.1 n (by omega)
    simp only [rev_succ, fresh, lo, List.headD_cons]
    constructor
    · intro h i hi; have st : g n < g (n + 1) := by split_ifs at h <;> omega
      exact (prefix_mono hr.2.1 (by omega : i ≤ n) (by omega)).trans_lt st
    · intro h; have ne := (h n (Nat.lt_succ_self _)).ne; rw [ite_eq_right ne]

-- The new endings, with n + 1 earlier entries in the valid prefix. Its greatest
-- value must have occurred exactly once. There is one final choice for each
-- strictly larger intervening value that fits the inversion bound.
private def endings (L : ℕ) : Finset (List ℕ) :=
  ((V L).filter fresh).biUnion fun r =>
    (Ico (r.headD 0 + 1) (L + 1)).image fun b => r.headD 0 :: b :: r

private lemma rev_end {n g} : revWord (n + 3) g ∈ endings (n + 1) ↔
    regular (n + 1) g ∧ (∀ i < n, g i < g n) ∧
      g n < g (n + 1) ∧ g (n + 1) ≤ n + 1 ∧ g (n + 2) = g n := by
  rw [endings, rev_succ (n + 2), rev_succ (n + 1)]
  simp only [mem_biUnion, mem_filter, mem_image, mem_Ico, List.cons.injEq]
  have hd : (revWord (n + 1) g).headD 0 = g n := by rw [rev_succ]; rfl
  constructor
  · rintro ⟨r, ⟨valid, fr⟩, b, ⟨gt, lt⟩, ct, rfl, rfl⟩
    have vr := (rev_valid _ _).mp valid; rw [hd] at ct gt
    exact ⟨vr, (rev_fresh vr).mp fr, by omega, by omega, ct.symm⟩
  · rintro ⟨vr, fr, gt, lt, ct⟩
    refine ⟨revWord (n + 1) g, ⟨(rev_valid _ _).mpr vr, (rev_fresh vr).mpr fr⟩,
      g (n + 1), ⟨?_, by omega⟩, ?_, rfl, rfl⟩ <;> omega

private lemma eight_mem (n) (f : Fin (n + 3) → ℕ) :
    ((∀ i, f i ≤ i.val) ∧ ∀ p ∈ eight, ¬ InvSeqContainsPattern f p) ↔
      (List.ofFn f).reverse ∈ W (n + 3) ∪ endings (n + 1) := by
  let g (i : ℕ) := if h : i < n + 3 then f ⟨i, h⟩ else 0
  have agree (i : Fin (n + 3)) : g i.val = f i := by simp [g, i.isLt]
  have rev : revWord (n + 3) g = (List.ofFn f).reverse := by simp [revWord, agree]
  have move (Q : ℕ → ℕ → ℕ → Prop) :
      ((∀ i, f i ≤ i.val) ∧ ∀ i j k : Fin (n + 3), i < j → j < k → Q (f i) (f j) (f k)) ↔
      (∀ i < n + 3, g i ≤ i) ∧ ∀ i j k, i < j → j < k → k < n + 3 → Q (g i) (g j) (g k) := by
    constructor
    · rintro ⟨b, t⟩; refine ⟨fun i hi => ?_, fun i j k ij jk hk => ?_⟩
      · exact (agree ⟨i, hi⟩) ▸ b ⟨i, hi⟩
      · simpa only [g, dite_eq_left (by omega : i < n + 3), dite_eq_left (by omega : j < n + 3),
          dite_eq_left hk] using t ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ ij jk
    · rintro ⟨b, t⟩
      refine ⟨fun i => agree i ▸ b i i.isLt, ?_⟩
      intro i j k ij jk; simpa only [agree] using t i j k ij jk k.isLt
  have base : (List.ofFn f).reverse ∈ W (n + 3) ↔ good9 (n + 3) g := by
    rw [← good_iff, avoid_iff]; exact move (fun x y z => x < z ∧ x ≤ y)
  rw [mem_union, base, ← rev, rev_end, eight_avoid, ← extra_iff]; exact move Up

private lemma disjoint_end (n) : Disjoint (W (n + 3)) (endings (n + 1)) := by
  apply disjoint_left.mpr; intro r hw he
  obtain ⟨t, ht, b, hb, rfl⟩ := (by simpa only [endings, mem_biUnion, mem_image] using he)
  obtain ⟨x, k, same, _, lo, _⟩ := mem_W_succ.mp hw
  obtain ⟨rfl, rfl⟩ := List.cons.inj same
  have hl := (mem_V.mp (mem_filter.mp ht).1).1
  cases t with
  | nil => simp at hl
  | cons c t => simp [lo'] at lo

private lemma eight_count (n) :
    invSeqAvoidCount eight (n + 3) = (W (n + 3)).card + (endings (n + 1)).card := by
  rw [← card_union_of_disjoint (disjoint_end n), invSeqAvoidCount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective
    (fun e => ⟨(List.ofFn e.1).reverse, (eight_mem n e.1).mp e.2⟩) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (List.ofFn_injective (List.reverse_injective (congrArg Subtype.val h)))
  · rintro ⟨r, mem⟩; have len : r.reverse.length = n + 3 := by
      rcases mem_union.mp mem with hw | he
      · obtain ⟨x, k, rfl, hk, _, _⟩ := mem_W_succ.mp hw; simp [(mem_V.mp hk).1]
      · obtain ⟨t, ht, b, _, rfl⟩ := (by simpa only [endings, mem_biUnion, mem_image] using he)
        simp [(mem_V.mp (mem_filter.mp ht).1).1]
    let e : Fin (n + 3) → ℕ := fun i => r.reverse[i.val]
    have he : List.ofFn e = r.reverse := by
      apply List.ext_getElem (by simp [len]); intro i h h'; rw [List.getElem_ofFn]
    refine ⟨⟨e, (eight_mem n e).mpr (by rw [he, List.reverse_reverse]; exact mem)⟩,
      Subtype.ext (by simp only; rw [he, List.reverse_reverse])⟩

private def gain (L : ℕ) (r : List ℕ) : ℤ := if fresh r then (L : ℤ) - r.headD 0 else 0
private def J (L : ℕ) : ℤ := ∑ r ∈ V L, gain L r

private lemma head_le {L r} (hv : r ∈ V L) : r.headD 0 ≤ L := by
  obtain ⟨len, vr⟩ := mem_V.mp hv
  cases r with
  | nil => simp
  | cons c t => have := (lt_length_of_mem vr) c (by simp); simp at len this ⊢; omega

private lemma card_end (L : ℕ) : ((endings L).card : ℤ) = J L := by
  rw [endings, card_biUnion (by
    intro r _ t _ ne; dsimp only [Function.onFun]; rw [disjoint_left]; intro x hx ht
    obtain ⟨b, _, rfl⟩ := mem_image.mp hx; obtain ⟨c, _, e⟩ := mem_image.mp ht
    exact ne (List.cons.inj (List.cons.inj e).2).2.symm)]
  rw [Nat.cast_sum]; unfold J gain; rw [← sum_filter]
  apply sum_congr rfl; intro r hr
  rw [card_image_of_injective _ (fun a b e => (List.cons.inj (List.cons.inj e).2).1), Nat.card_Ico,
    Nat.cast_sub (by have := head_le (mem_filter.mp hr).1; omega)]; push_cast; ring

-- A duplicated final maximum in a valid word is obtained in just one way, by
-- duplicating a formerly singleton maximum. Its contribution supplies J(L).
private def dupLoss (L : ℕ) (r : List ℕ) : ℤ := if fresh r then 0 else (L : ℤ) - 1 - r.headD 0

private lemma dup_sum (L : ℕ) : (∑ t ∈ V (L + 1), dupLoss (L + 1) t) = J L := by
  rw [show V (L + 1) = (V L).biUnion (fun r => (Ico (lo r) (L + 1)).image (· :: r)) from rfl,
    sum_cons]
  unfold J; apply sum_congr rfl; intro r hr
  have len := (mem_V.mp hr).1; have bound := head_le hr
  cases r with
  | nil => simp only [List.length_nil] at len; subst L; decide
  | cons c t =>
    have loBounds := lo_cons_eq (a := c) (r := t)
    have low : c ≤ lo (c :: t) := by omega
    have valid (a) : dupLoss (L + 1) (a :: c :: t) = if a = c then (L : ℤ) - c else 0 := by
      by_cases eq : a = c
      · subst a; simp [dupLoss, fresh, lo]
      · simp [dupLoss, fresh, lo, eq, Ne.symm eq]
    simp_rw [valid]; simp only [sum_ite_eq', mem_Ico]
    simp only [gain, fresh, List.headD_cons] at *; split_ifs <;> omega

-- Adding the new-ending counts at successive lengths cancels the contribution
-- of duplicate final maxima, leaving the first difference of Motzkin counts.
private lemma sum_step (L : ℕ) : J (L + 1) + J L = ((V (L + 2)).card : ℤ) - (V (L + 1)).card := by
  rw [← dup_sum L, J, ← sum_add_distrib, card_V_succ (L + 1),
    card_eq_sum_ones (V (L + 1)), Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro r hr
  have len := (mem_V.mp hr).1; cases r with
  | nil => simp at len
  | cons a t =>
    have bounds := lo_cons_eq (a := a) (r := t)
    simp only [gain, dupLoss, fresh, List.headD_cons]; push_cast; split_ifs <;> omega

private noncomputable def Δ : ℚ⟦X⟧ :=
  invSeqAvoidGF eight - invSeqAvoidGF invSeqAvoidGF_nine_patterns.B

private lemma small_eq {n : ℕ} (hn : n < 3) :
    invSeqAvoidCount eight n = invSeqAvoidCount invSeqAvoidGF_nine_patterns.B n := by
  unfold invSeqAvoidCount; congr 2; ext f; simp [not_invSeqContainsPattern_of_lt hn]

private lemma coeff_diff (n) : coeff (n + 3) Δ = (J (n + 1) : ℚ) := by
  rw [Δ, map_sub, (coeff_invSeqAvoidGF eight (n + 2)).2, (coeff_invSeqAvoidGF _ (n + 2)).2,
    eight_count, count_eq,
    ← card_end]; push_cast; ring

private lemma diff_eq : (1 + X) * Δ = X * ((1 - X) * P - 1) := by
  have h0 : coeff 0 Δ = 0 := by
    rw [Δ, map_sub, (coeff_invSeqAvoidGF eight 0).1,
      (coeff_invSeqAvoidGF invSeqAvoidGF_nine_patterns.B 0).1, sub_self]
  have sm (k) (hk : k + 1 < 3) : coeff (k + 1) Δ = 0 := by
    rw [Δ, map_sub, (coeff_invSeqAvoidGF _ k).2, (coeff_invSeqAvoidGF _ k).2, small_eq hk, sub_self]
  have v0 : coeff 0 P = 1 := by simp [P, card_V_small.1]
  have v1 : coeff 1 P = 1 := by simp [P, card_V_small.2.1]
  have v2 : coeff 2 P = 2 := by simp [P, card_V_small.2.2.1]
  have j1 : J 1 = 1 := by decide
  ext n; rw [add_mul, one_mul, map_add, sub_mul, one_mul]
  rcases n with _ | n
  · simp [h0]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, map_sub, map_sub]
    rcases n with _ | n
    · rw [sm 0 (by decide), h0, v0]; simp
    · rw [coeff_succ_X_mul]; simp only [coeff_one, Nat.succ_ne_zero, ite_false, sub_zero]
      rcases n with _ | _ | n
      · norm_num [sm, v0, v1]
      · rw [coeff_diff 0, j1, sm 1 (by decide), v1, v2]; norm_num
      · rw [coeff_diff (n + 1), coeff_diff n]; simp only [P, coeff_mk]
        exact_mod_cast sum_step (n + 1)

private lemma radical (s : ℚ⟦X⟧) (hs : constantCoeff s = 1) (sq : s ^ 2 = 1 - 2 * X - 3 * X ^ 2) :
    s = 1 - X - 2 * X ^ 2 * P := by
  have nine := MetaMathlibExt.invSeqAvoidGF_nine_patterns s hs sq
  change 2 * X ^ 2 * (1 + X) * invSeqAvoidGF invSeqAvoidGF_nine_patterns.B =
    2 - 3 * X - 3 * X ^ 2 + (X - 2) * s at nine
  apply mul_left_cancel₀ (a := (2 - X : ℚ⟦X⟧))
    (by intro h; have z := congrArg constantCoeff h
        rw [map_sub, constantCoeff_X, map_zero, sub_zero, map_ofNat] at z; norm_num at z)
  linear_combination nine - 2 * X ^ 2 * G_eq

end EightPatternEndings

open EightPatternEndings PowerSeries in
/-- **Inversion sequences avoiding $\{000, 100, 101, 102, 110, 120, 201, 210\}$.** Let
$B = \{000, 100, 101, 102, 110, 120, 201, 210\}$, where a pattern is written as a digit string
($101$ is the triple $(1, 0, 1)$), and let
$F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n \in \mathbb{Q}[[x]]$ be the generating function of the
inversion sequences avoiding every pattern in $B$. For every power series $s \in \mathbb{Q}[[x]]$
with constant term $1$ and $s^2 = 1 - 2x - 3x^2$,
$$2x^2(1 + x) F_B(x) = 2 - 2x - 5x^2 - x^3 - (2 - x^2) s.$$

This is the closed form
$F_B(x) = (2 - 2x - 5x^2 - x^3 - (2 - x^2)\sqrt{1 - 2x - 3x^2}) / (2x^2(1 + x))$ with the
denominator cleared, $s$ standing for $\sqrt{1 - 2x - 3x^2}$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 21 (`integers-2024-A76-thm-21`). -/
public theorem invSeqAvoidGF_000_100_101_102_110_120_201_210 :
    ∀ s : ℚ⟦X⟧, constantCoeff s = 1 → s ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
      2 * X ^ 2 * (1 + X) *
          invSeqAvoidGF ({![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
            ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)) =
        2 - 2 * X - 5 * X ^ 2 - X ^ 3 - (2 - X ^ 2) * s := by
  intro s hs sq
  rw [radical s hs sq]
  change 2 * X ^ 2 * (1 + X) * invSeqAvoidGF eight = _
  have h := diff_eq
  unfold Δ at h
  linear_combination 2 * X ^ 2 * h + 2 * X ^ 2 * invSeqAvoidGF_nine_patterns.G_eq

end MetaMathlibExt
