/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
public import MathlibExt.Combinatorics.Enumerative.MotzkinNumber
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import MathlibExt.Combinatorics.Enumerative.LuckyCarsIncreasing
import MathlibExt.Combinatorics.Enumerative.NondecreasingParkingFunctionDyckWord

/-!
# Class 86 and nondecreasing weak ascent sequences

The Class 86 avoiders split into nondecreasing words and words with a unique descent to zero.
The position of the second zero determines the deletion used in Theorem 4 of Callan–Mansour.
For Proposition 1, the nondecreasing words correspond to nondecreasing parking functions;
the additional restriction that they avoid `000` gives the same Motzkin count used for Class 86.
-/

namespace MetaMathlibExt
namespace WeakAscentClass86

open List

private inductive Variant where
  | p | q | r

private def patterns : Variant → Finset (List ℕ)
  | .p => {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 2, 0]}
  | .q => {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 0, 2]}
  | .r => {[0, 0, 0], [0, 2, 1], [1, 1, 0], [1, 2, 0]}

private def Bad (s : Variant) (a b c : ℕ) : Prop :=
  (a = b ∧ b = c) ∨ (a < c ∧ c < b) ∨
    match s with
    | .p => (a = c ∧ b < a) ∨ (c < a ∧ a < b)
    | .q => (a = c ∧ b < a) ∨ (b < a ∧ a < c)
    | .r => (a = b ∧ c < a) ∨ (c < a ∧ a < b)

private def Avoid (s : Variant) (w : List ℕ) : Prop :=
  ∀ ⦃a b c⦄, [a, b, c] <+ w → ¬ Bad s a b c

private def NoTriple (w : List ℕ) : Prop :=
  ∀ ⦃a : ℕ⦄, ¬ [a, a, a] <+ w

/-- A triple is order-isomorphic to the pattern exactly when all six comparisons agree. -/
private theorem triplePattern_iff {w : List ℕ} {x y z : ℕ} :
    ContainsPattern w [x, y, z] ↔ ∃ a b c, [a, b, c] <+ w ∧
      ((a < b ↔ x < y) ∧ (b < a ↔ y < x) ∧ (a < c ↔ x < z) ∧ (c < a ↔ z < x) ∧
        (b < c ↔ y < z) ∧ (c < b ↔ z < y)) := by
  constructor
  · rintro ⟨u, hu, hl, hc⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    refine ⟨a, b, c, hu, ?_⟩
    simp only [length_cons, length_nil, Nat.forall_lt_succ_left] at hc
    simpa [List.getD, and_assoc, and_left_comm, and_comm] using hc
  · rintro ⟨a, b, c, hu, hc⟩
    refine ⟨[a, b, c], hu, rfl, ?_⟩
    simp only [length_cons, length_nil, Nat.forall_lt_succ_left]
    simpa [List.getD, and_assoc, and_left_comm, and_comm] using hc

private theorem avoid_iff (s : Variant) (w : List ℕ) :
    (∀ p ∈ patterns s, ¬ ContainsPattern w p) ↔ Avoid s w := by
  cases s <;> simp [patterns, triplePattern_iff, Avoid, Bad] <;> grind

private theorem Avoid.noTriple {s : Variant} {w : List ℕ} (h : Avoid s w) : NoTriple w := by
  intro a hsub
  exact h hsub (Or.inl ⟨rfl, rfl⟩)

private theorem Avoid.not_021 {s : Variant} {w : List ℕ} (h : Avoid s w)
    {a b c : ℕ} (hsub : [a, b, c] <+ w) (hac : a < c) (hcb : c < b) : False :=
  h hsub (Or.inr (Or.inl ⟨hac, hcb⟩))

/-- For a nondecreasing word, 000 is the only obstruction among the Class 86 patterns. -/
private theorem avoid_of_pairwise {s : Variant} {w : List ℕ}
    (hw : w.Pairwise (· ≤ ·)) (h0 : NoTriple w) : Avoid s w := by
  intro a b c hsub hbad
  have hp := hw.sublist hsub
  have hab : a ≤ b := (pairwise_cons.mp hp).1 _ (by simp)
  have hbc : b ≤ c := (pairwise_cons.mp (pairwise_cons.mp hp).2).1 _ (by simp)
  have hnot : ¬ (a = b ∧ b = c) := by
    rintro ⟨rfl, rfl⟩
    exact h0 hsub
  cases s <;> simp only [Bad] at hbad <;> omega

/-- The initial zero and avoidance of 021 force all positive letters to be nondecreasing. -/
private theorem positive_pairwise {s : Variant} {t u : List ℕ}
    (hav : Avoid s (0 :: t)) (hu : u <+ t) (hpos : ∀ x ∈ u, 0 < x) :
    u.Pairwise (· ≤ ·) := by
  apply pairwise_of_forall_sublist
  intro a b hsub
  by_contra! hba
  exact hav.not_021 ((hsub.trans hu).cons_cons 0) (hpos _ (hsub.subset (by simp))) hba

private theorem split_first_zero (t : List ℕ) :
    (∀ x ∈ t, 0 < x) ∨ ∃ u v, t = u ++ 0 :: v ∧ ∀ x ∈ u, 0 < x := by
  induction t with
  | nil => exact Or.inl (by simp)
  | cons x t ih =>
    cases x with
    | zero => exact Or.inr ⟨[], t, rfl, by simp⟩
    | succ x =>
      rcases ih with hp | ⟨u, v, rfl, hp⟩
      · refine Or.inl ?_
        intro a ha
        rcases mem_cons.mp ha with rfl | ha
        · exact Nat.succ_pos _
        · exact hp a ha
      · refine Or.inr ⟨(x + 1) :: u, v, rfl, ?_⟩
        intro a ha
        rcases mem_cons.mp ha with rfl | ha
        · exact Nat.succ_pos _
        · exact hp a ha

/-- Every nondecreasing obstruction comes from a second zero after a nonempty positive prefix. -/
private theorem second_zero_decomp {s : Variant} {t : List ℕ}
    (h : Avoid s (0 :: t)) (hn : ¬ (0 :: t).Pairwise (· ≤ ·)) :
    ∃ u v, t = u ++ 0 :: v ∧ u ≠ [] ∧ (∀ x ∈ u ++ v, 0 < x) ∧
      (u ++ v).Pairwise (· ≤ ·) := by
  rcases split_first_zero t with hp | ⟨u, v, rfl, hu⟩
  · exact (hn (pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,
      positive_pairwise h (Sublist.refl _) hp⟩)).elim
  · have hv : ∀ x ∈ v, 0 < x := by
      intro x hx
      by_contra! hzero
      have he : x = 0 := by omega
      subst x
      have hs : [0, 0] <+ u ++ 0 :: v :=
        ((singleton_sublist.mpr hx).cons_cons 0).trans (sublist_append_right _ _)
      exact h.noTriple (hs.cons_cons 0)
    have hpos : ∀ x ∈ u ++ v, 0 < x := by
      intro x hx
      exact (mem_append.mp hx).elim (hu x) (hv x)
    have hv' : v <+ 0 :: v := (Sublist.refl _).cons 0
    have hsort := positive_pairwise h ((Sublist.refl u).append hv') hpos
    refine ⟨u, v, rfl, ?_, hpos, hsort⟩
    rintro rfl
    exact hn (pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,
      pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, by simpa using hsort⟩⟩)

private theorem weakAscents_eq_length_sub_one {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) :
    wordWeakAscents w = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have hp := pairwise_cons.mp hw
      have hab : a ≤ b := hp.1 _ (by simp)
      rw [wordWeakAscents, ite_eq_left hab, ih hp.2]
      simp only [length_cons]
      omega

private theorem weakAscentSeq_iff_index {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) :
    IsWeakAscentSeq w ↔ ∀ i (h : i < w.length), w[i]'h ≤ i := by
  have ht (i : ℕ) (hi : i < w.length) :
      wordWeakAscents (w.take i) = i - 1 := by
    rw [weakAscents_eq_length_sub_one (hw.sublist (take_sublist _ _)), length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  constructor
  · intro h i hi
    obtain rfl | hp := eq_or_ne i 0
    · simpa only [h.1 hi] using Nat.zero_le 0
    · have hle := h.2 i hi
      rw [ht i hi] at hle
      omega
  · intro h
    refine ⟨fun hi => Nat.eq_zero_of_le_zero (h 0 hi), fun i hi => ?_⟩
    rw [ht i hi]
    exact (h i hi).trans (by omega)

private theorem sublist_middle {a b : ℕ} {u v : List ℕ} (ha : a ∈ u) (hb : b ∈ v) :
    [a, 0, b] <+ u ++ 0 :: v :=
  (singleton_sublist.mpr ha).append ((singleton_sublist.mpr hb).cons_cons 0)

private theorem sublist_end {a b : ℕ} {u v : List ℕ} (h : [a, b] <+ u) :
    [a, b, 0] <+ u ++ 0 :: v :=
  h.append (singleton_sublist.mpr (by simp))

private theorem weakAscentSeq_first_positive {x : ℕ} {u : List ℕ}
    (hw : IsWeakAscentSeq (0 :: x :: u)) (hx : 0 < x) : x = 1 := by
  have hle := hw.2 1 (by simp)
  simp [wordWeakAscents] at hle
  omega

/-- Avoiding 120 prevents a strict rise between the two zeros. The weak-ascent bound
makes the first of those positive letters one. -/
private theorem prefix_eq_replicate_one {s : Variant} {u v : List ℕ}
    (hv : s = .p ∨ s = .r) (hw : IsWeakAscentSeq (0 :: (u ++ 0 :: v)))
    (hav : Avoid s (0 :: (u ++ 0 :: v))) (hpos : ∀ x ∈ u, 0 < x) (hu : u ≠ [])
    (hs : u.Pairwise (· ≤ ·)) : u = replicate u.length 1 := by
  have one_of_mem (x : ℕ) (hx : x ∈ u) : x = 1 := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hu
    have ha : a = 1 := weakAscentSeq_first_positive (by simpa using hw) (hpos _ (by simp))
    rcases mem_cons.mp hx with rfl | hx
    · exact ha
    · have hax : a ≤ x := (pairwise_cons.mp hs).1 x hx
      have hn : ¬ a < x := by
        intro hlt
        have ht := sublist_end (v := v) ((singleton_sublist.mpr hx).cons_cons a)
        have h := hav (ht.cons 0)
        rcases hv with rfl | rfl <;> simp [Bad, hpos a (by simp), hlt] at h
      omega
  clear hv hw hav hpos hu hs v
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha := one_of_mem a (by simp)
    have h := ih (fun x hx => one_of_mem x (mem_cons_of_mem _ hx))
    calc
      a :: u = 1 :: replicate u.length 1 := congrArg₂ List.cons ha h
      _ = replicate (a :: u).length 1 := rfl

private theorem q_no_suffix {u v : List ℕ} (hav : Avoid .q (0 :: (u ++ 0 :: v)))
    (hu : u ≠ []) (hpos : ∀ x ∈ u ++ v, 0 < x) : v = [] := by
  by_contra hne
  obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha := hpos a (by simp)
  have hb := hpos b (by simp)
  have hab : [a, b] <+ (a :: u) ++ 0 :: b :: v := by
    exact (singleton_sublist.mpr (by simp)).append (singleton_sublist.mpr (by simp))
  have h1 : b ≥ a := by
    by_contra! h
    exact hav.not_021 (hab.cons_cons 0) hb h
  have hs : [a, 0, b] <+ (a :: u) ++ 0 :: b :: v := sublist_middle (by simp) (by simp)
  have h := hav (hs.cons 0)
  simp only [Bad] at h
  omega

private theorem p_suffix_ge_two {u v : List ℕ} (hav : Avoid .p (0 :: (u ++ 0 :: v)))
    (hu : 1 ∈ u) (hpos : ∀ x ∈ v, 0 < x) {b : ℕ} (hb : b ∈ v) : 2 ≤ b := by
  have hs := sublist_middle hu hb
  have h := hav (hs.cons 0)
  have hp := hpos b hb
  simp only [Bad] at h
  omega

private theorem noTriple_iff_count {w : List ℕ} : NoTriple w ↔ ∀ a, w.count a ≤ 2 := by
  constructor
  · intro h a
    by_contra! ha
    exact h (replicate_sublist_iff.mpr (by omega : 3 ≤ w.count a))
  · intro h a ha
    have hc : 3 ≤ w.count a := replicate_sublist_iff.mp ha
    have := h a
    omega

private theorem triple_append {a b c : ℕ} {u v : List ℕ} :
    [a, b, c] <+ u ++ v ↔ [a, b, c] <+ u ∨ ([a, b] <+ u ∧ c ∈ v) ∨
      (a ∈ u ∧ [b, c] <+ v) ∨ [a, b, c] <+ v := by
  rw [sublist_append_iff]
  simp [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm, or_left_comm, or_assoc]

private theorem avoid_q_of_form {t : List ℕ}
    (ht : (0 :: t).Pairwise (· ≤ ·)) (h0 : NoTriple ((0 :: t) ++ [0])) :
    Avoid .q ((0 :: t) ++ [0]) := by
  intro a b c hsub hbad
  have hn : ¬ (a = b ∧ b = c) := by
    rintro ⟨rfl, rfl⟩
    exact h0 hsub
  rcases triple_append.mp hsub with h | ⟨_, hc⟩ | ⟨_, h⟩ | h
  · have hn0 : NoTriple (0 :: t) := by
      intro a ha
      exact h0 (ha.trans (sublist_append_left _ _))
    exact avoid_of_pairwise ht hn0 h hbad
  · have he : c = 0 := by simpa using hc
    simp only [Bad] at hbad
    omega
  · have := h.length_le
    simp at this
  · have := h.length_le
    simp at this

/-- For P and R the positive prefix is one or two ones; R allows only one. -/
private theorem short_descent_prefix {s : Variant} {u v : List ℕ}
    (hv : s = .p ∨ s = .r) (hw : IsWeakAscentSeq (0 :: (u ++ 0 :: v)))
    (hav : Avoid s (0 :: (u ++ 0 :: v))) (hpos : ∀ x ∈ u, 0 < x) (hu : u ≠ [])
    (hs : u.Pairwise (· ≤ ·)) :
    ∃ k : ℕ, u = replicate k 1 ∧ 1 ≤ k ∧ k ≤ 2 ∧ (s = .r → k = 1) := by
  have hrep := prefix_eq_replicate_one hv hw hav hpos hu hs
  let k := u.length
  have hk : 1 ≤ k := by
    cases u with
    | nil => exact (hu rfl).elim
    | cons a u => simp [k]
  have hsub : u <+ u ++ 0 :: v := sublist_append_left _ _
  have hk2 : k ≤ 2 := by
    by_contra! hp
    have ht : [1, 1, 1] <+ u := by
      have he : [1, 1, 1] <+ replicate k 1 :=
        (replicate_sublist_replicate 1).mpr (by omega : 3 ≤ k)
      exact hrep.symm ▸ he
    exact hav.noTriple ((ht.trans hsub).cons 0)
  refine ⟨k, hrep, hk, hk2, ?_⟩
  rintro rfl
  by_contra hne
  have ht : [1, 1] <+ u := by
    have he : [1, 1] <+ replicate k 1 :=
      (replicate_sublist_replicate 1).mpr (by omega : 2 ≤ k)
    exact hrep.symm ▸ he
  have hn := hav ((sublist_end (v := v) ht).cons 0)
  simp [Bad] at hn

private theorem zero_cons_of_nonmonotone {w : List ℕ} (hw : IsWeakAscentSeq w)
    (h : ¬ w.Pairwise (· ≤ ·)) : ∃ t, w = 0 :: t := by
  cases w with
  | nil => exact (h (by simp)).elim
  | cons a t =>
    have ha : a = 0 := hw.1 (by simp)
    exact ⟨t, by rw [ha]⟩

private def descentPrefix (k : ℕ) : List ℕ := (0 :: replicate k 1) ++ [0]

private theorem mem_descentPrefix_le_one {k a : ℕ} (h : a ∈ descentPrefix k) : a ≤ 1 := by
  simp [descentPrefix, mem_replicate] at h
  omega

/-- For P and R, once the final zero of the short prefix has passed, the only
remaining constraint not supplied by the nondecreasing tail and its lower bound is 000. -/
private theorem avoid_pr_of_form {s : Variant} {k : ℕ} {t : List ℕ}
    (hs : s = .p ∨ s = .r) (hk : 1 ≤ k ∧ k ≤ 2) (hr : s = .r → k = 1)
    (ht : t.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ t, 0 < x) (hp : s = .p → ∀ x ∈ t, 2 ≤ x)
    (h0 : NoTriple (descentPrefix k ++ t)) : Avoid s (descentPrefix k ++ t) := by
  intro a b c hsub hbad
  have hn : ¬ (a = b ∧ b = c) := by
    rintro ⟨rfl, rfl⟩
    exact h0 hsub
  rcases triple_append.mp hsub with hx | ⟨hx, hc⟩ | ⟨ha, hx⟩ | hx
  · have ha := mem_descentPrefix_le_one (hx.subset (by simp : a ∈ [a, b, c]))
    have hb := mem_descentPrefix_le_one (hx.subset (by simp : b ∈ [a, b, c]))
    have hc := mem_descentPrefix_le_one (hx.subset (by simp : c ∈ [a, b, c]))
    rcases hs with rfl | rfl
    · have hcases : k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl <;>
        simp [descentPrefix, replicate_succ, cons_sublist_cons'] at hx <;>
        simp only [Bad] at hbad <;> grind
    · obtain rfl := hr rfl
      simp [descentPrefix, cons_sublist_cons'] at hx
      simp only [Bad] at hbad
      grind
  · have ha := mem_descentPrefix_le_one (hx.subset (by simp : a ∈ [a, b]))
    have hb := mem_descentPrefix_le_one (hx.subset (by simp : b ∈ [a, b]))
    have hc1 := hpos c hc
    rcases hs with rfl | rfl
    · have := hp rfl c hc
      simp only [Bad] at hbad
      omega
    · simp only [Bad] at hbad
      omega
  · have ha1 := mem_descentPrefix_le_one ha
    have hb := hx.subset (by simp : b ∈ [b, c])
    have hc := hx.subset (by simp : c ∈ [b, c])
    have hbc := (pairwise_cons.mp (ht.sublist hx)).1 c (by simp)
    have hb1 := hpos b hb
    have hc1 := hpos c hc
    rcases hs with rfl | rfl
    · have := hp rfl c hc
      simp only [Bad] at hbad
      omega
    · simp only [Bad] at hbad
      omega
  · have hn0 : NoTriple t := by
      intro a ha
      exact h0 (ha.trans (sublist_append_right _ _))
    exact avoid_of_pairwise ht hn0 hx hbad

private theorem weakAscentSeq_q_form_iff {t : List ℕ} (ht : (0 :: t).Pairwise (· ≤ ·)) :
    IsWeakAscentSeq (0 :: (t ++ [0])) ↔ ∀ i (hi : i < t.length), t[i]'hi ≤ i + 1 := by
  have htakes (i : ℕ) (hi : i < t.length) :
      wordWeakAscents ((0 :: (t ++ [0])).take (i + 1)) = i := by
    have hs : 0 :: t.take i <+ 0 :: t := (take_sublist _ _).cons_cons 0
    rw [take_succ_cons, take_append_of_le_length (Nat.le_of_lt hi),
      weakAscents_eq_length_sub_one (ht.sublist hs)]
    simp [length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  constructor
  · intro hw i hi
    have h := hw.2 (i + 1) (by simp; omega)
    simpa only [getElem_cons_succ, getElem_append_left hi, htakes i hi] using h
  · intro hw
    refine ⟨fun _ => rfl, fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      by_cases hin : i < t.length
      · simpa only [getElem_cons_succ, getElem_append_left hin, htakes i hin] using hw i hin
      · have he : i = t.length := by
          simp only [length_cons, length_append, length_nil] at hi
          omega
        simp [getElem_concat_length he]

private theorem weakAscentSeq_pr_form_iff {k : ℕ} {t : List ℕ}
    (hk : k = 1 ∨ k = 2) (ht : (0 :: t).Pairwise (· ≤ ·)) :
    IsWeakAscentSeq (descentPrefix k ++ t) ↔
      ∀ i (hi : i < t.length), t[i]'hi ≤ k + i + 1 := by
  have htakes (i : ℕ) (hi : i < t.length) :
      wordWeakAscents ((descentPrefix k ++ t).take ((descentPrefix k).length + i)) = k + i := by
    rw [take_length_add_append]
    have hmain : wordWeakAscents (0 :: t.take i) = i := by
      have sub : 0 :: t.take i <+ 0 :: t := (take_sublist _ _).cons_cons 0
      rw [weakAscents_eq_length_sub_one (ht.sublist sub)]
      simp [length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    rcases hk with rfl | rfl
    · simp [descentPrefix, wordWeakAscents, hmain]
    · simp [descentPrefix, wordWeakAscents, hmain]
      omega
  constructor
  · intro hw i hi
    have hb : (descentPrefix k).length + i < (descentPrefix k ++ t).length := by
      simp [hi]
    have h := hw.2 _ hb
    rw [htakes i hi, getElem_append_right (by omega)] at h
    simpa only [Nat.add_sub_cancel_left] using h
  · intro hw
    refine ⟨?_, fun i hi => ?_⟩
    · intro he
      simp [descentPrefix]
    · by_cases hir : (descentPrefix k).length ≤ i
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hir
        have hj : j < t.length := by simpa using hi
        rw [htakes j hj, getElem_append_right hir]
        simpa only [Nat.add_sub_cancel_left] using hw j hj
      · have hlt : i < (descentPrefix k).length := by omega
        rw [getElem_append_left hlt]
        have hm : (descentPrefix k)[i]'hlt ∈ descentPrefix k := getElem_mem hlt
        have := mem_descentPrefix_le_one hm
        omega

private def Flat (w : List ℕ) : Prop :=
  w.Pairwise (· ≤ ·) ∧ NoTriple w ∧ IsWeakAscentSeq w

private theorem shift_unshift {t : List ℕ} (ht : ∀ x ∈ t, 0 < x) :
    (t.map (· - 1)).map Nat.succ = t := by
  rw [map_map]
  calc
    t.map (Nat.succ ∘ (· - 1)) = t.map id := by
      apply map_congr_left
      intro a ha
      have := ht a ha
      simp only [Function.comp_apply, id_eq]
      omega
    _ = t := by simp

private theorem count_zero_map_succ (t : List ℕ) : (t.map Nat.succ).count 0 = 0 := by
  apply count_eq_zero_of_not_mem
  simp

private theorem count_succ_map_succ (t : List ℕ) (a : ℕ) :
    (t.map Nat.succ).count a.succ = t.count a := by
  exact List.count_map_of_injective t Nat.succ (fun _ _ h => Nat.succ.inj h) a

private def decodeQ (t : List ℕ) : List ℕ := (0 :: t.map Nat.succ) ++ [0]

private theorem noTriple_decodeQ_iff (t : List ℕ) : NoTriple (decodeQ t) ↔ NoTriple t := by
  simp only [noTriple_iff_count]
  constructor
  · intro h a
    simpa [decodeQ, count_succ_map_succ, count_singleton] using h a.succ
  · intro h a
    cases a with
    | zero => simp [decodeQ, count_zero_map_succ]
    | succ a => simpa [decodeQ, count_succ_map_succ, count_singleton] using h a

private theorem pairwise_shift (t : List ℕ) (ht : t.Pairwise (· ≤ ·)) :
    (0 :: t.map Nat.succ).Pairwise (· ≤ ·) :=
  pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,
    ht.map Nat.succ (fun _ _ h => Nat.succ_le_succ h)⟩

private theorem weakAscentSeq_decodeQ_iff {t : List ℕ} (ht : t.Pairwise (· ≤ ·)) :
    IsWeakAscentSeq (decodeQ t) ↔ IsWeakAscentSeq t := by
  simp only [decodeQ, cons_append]
  rw [weakAscentSeq_q_form_iff (pairwise_shift t ht), weakAscentSeq_iff_index ht]
  constructor
  · intro h i hi
    have h' := h i (by simpa using hi)
    simp only [getElem_map] at h'
    omega
  · intro h i hi
    have h' := h i (by simpa using hi)
    simp only [getElem_map]
    omega

private theorem decodeQ_injective : Function.Injective decodeQ := by
  intro x y h
  have hm : x.map Nat.succ = y.map Nat.succ := by
    simpa only [decodeQ, cons_append, cons.injEq, true_and, append_cancel_right_eq] using h
  have e := congrArg (List.map (· - 1)) hm
  simpa [map_map, Function.comp_def] using e

private theorem decodeQ_nonmonotone {t : List ℕ} (ht : t ≠ []) :
    ¬ (decodeQ t).Pairwise (· ≤ ·) := by
  intro h
  obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil ht
  have hs : [a.succ, 0] <+ decodeQ (a :: u) := by
    change [a.succ, 0] <+ (0 :: a.succ :: u.map Nat.succ) ++ [0]
    exact (singleton_sublist.mpr (by simp)).append (Sublist.refl [0])
  have hle := (pairwise_cons.mp (h.sublist hs)).1 0 (by simp)
  omega

private theorem decodeQ_spec {t : List ℕ} (ht : Flat t) (hn : t ≠ []) :
    IsWeakAscentSeq (decodeQ t) ∧ Avoid .q (decodeQ t) ∧
      ¬ (decodeQ t).Pairwise (· ≤ ·) :=
  ⟨(weakAscentSeq_decodeQ_iff ht.1).2 ht.2.2,
    avoid_q_of_form (pairwise_shift t ht.1) ((noTriple_decodeQ_iff t).2 ht.2.1),
    decodeQ_nonmonotone hn⟩

private theorem nonmonotone_q_form {w : List ℕ} (hw : IsWeakAscentSeq w)
    (hav : Avoid .q w) (hn : ¬ w.Pairwise (· ≤ ·)) :
    ∃ t, t ≠ [] ∧ Flat t ∧ w = decodeQ t := by
  obtain ⟨v, rfl⟩ := zero_cons_of_nonmonotone hw hn
  obtain ⟨u, t, rfl, hu, hpos, hs⟩ := second_zero_decomp hav hn
  have he : t = [] := q_no_suffix hav hu hpos
  subst t
  simp only [append_nil] at hpos hs
  let v := u.map (· - 1)
  have hs' : v.Pairwise (· ≤ ·) := hs.map _ (fun a b h => by omega)
  have hdecode : 0 :: (u ++ [0]) = decodeQ v := by
    unfold decodeQ v
    rw [shift_unshift hpos]
    simp
  change IsWeakAscentSeq (0 :: (u ++ [0])) at hw
  change Avoid .q (0 :: (u ++ [0])) at hav
  rw [hdecode] at hw hav
  refine ⟨v, by simpa [v] using hu, ⟨hs', ?_, ?_⟩, hdecode⟩
  · exact (noTriple_decodeQ_iff v).1 hav.noTriple
  · exact (weakAscentSeq_decodeQ_iff hs').1 hw

private def encodePR (k : ℕ) (t : List ℕ) : List ℕ := replicate k 0 ++ t

private def decodePR (k : ℕ) (t : List ℕ) : List ℕ := descentPrefix k ++ t.map Nat.succ

private theorem noTriple_decodePR_iff (k : ℕ) (t : List ℕ) :
    NoTriple (decodePR k t) ↔ NoTriple (encodePR k t) := by
  have hc (a : ℕ) : (decodePR k t).count a.succ = (encodePR k t).count a := by
    cases a with
    | zero => simp [decodePR, encodePR, descentPrefix, count_succ_map_succ]
    | succ a =>
      simp [decodePR, encodePR, descentPrefix, count_succ_map_succ, count_replicate]
  simp only [noTriple_iff_count]
  constructor
  · intro h a
    exact hc a ▸ h a.succ
  · intro h a
    cases a with
    | zero => simp [decodePR, descentPrefix, count_zero_map_succ, count_replicate]
    | succ a => exact (hc a).symm ▸ h a

private theorem pairwise_encodePR (k : ℕ) {t : List ℕ} (ht : t.Pairwise (· ≤ ·)) :
    (encodePR k t).Pairwise (· ≤ ·) := by
  apply pairwise_append.mpr
  refine ⟨?_, ht, ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [replicate_succ, pairwise_cons]
      exact ⟨fun _ _ => Nat.zero_le _, ih⟩
  · intro a ha b _
    rw [eq_of_mem_replicate ha]
    exact Nat.zero_le b

private theorem weakAscentSeq_encodePR_iff (k : ℕ) {t : List ℕ} (ht : t.Pairwise (· ≤ ·)) :
    IsWeakAscentSeq (encodePR k t) ↔ ∀ i (hi : i < t.length), t[i]'hi ≤ k + i := by
  rw [weakAscentSeq_iff_index (pairwise_encodePR k ht)]
  change (∀ i (hi : i < (replicate k 0 ++ t).length),
    (replicate k 0 ++ t)[i]'hi ≤ i) ↔ _
  constructor
  · intro h i hi
    have h' := h (k + i) (by simp [hi])
    rw [getElem_append_right (by simp)] at h'
    simpa only [length_replicate, Nat.add_sub_cancel_left] using h'
  · intro h i hi
    by_cases hlt : i < k
    · rw [getElem_append_left (by simpa using hlt), getElem_replicate]
      exact Nat.zero_le _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ i)
      have hj : j < t.length := by simpa using hi
      rw [getElem_append_right (by simp)]
      simpa only [length_replicate, Nat.add_sub_cancel_left] using h j hj

private theorem weakAscentSeq_decodePR_iff {k : ℕ} {t : List ℕ}
    (hk : k = 1 ∨ k = 2) (ht : t.Pairwise (· ≤ ·)) :
    IsWeakAscentSeq (decodePR k t) ↔ IsWeakAscentSeq (encodePR k t) := by
  rw [decodePR, weakAscentSeq_pr_form_iff hk (pairwise_shift t ht), weakAscentSeq_encodePR_iff k ht]
  constructor
  · intro h i hi
    have h' := h i (by simpa using hi)
    simp only [getElem_map] at h'
    omega
  · intro h i hi
    have h' := h i (by simpa using hi)
    simp only [getElem_map]
    omega

private theorem decodePR_nonmonotone {k : ℕ} {t : List ℕ} (hk : 1 ≤ k) :
    ¬ (decodePR k t).Pairwise (· ≤ ·) := by
  intro h
  have hs : [1] <+ replicate k 1 := (replicate_sublist_replicate 1).mpr hk
  have hsub : [1, 0] <+ decodePR k t := by
    have hh := (hs.cons 0).append (Sublist.refl [0])
    exact hh.trans (sublist_append_left _ _)
  have hle : 1 ≤ 0 := (pairwise_cons.mp (h.sublist hsub)).1 0 (by simp)
  omega

private theorem decodePR_spec {s : Variant} {k : ℕ} {t : List ℕ}
    (hs : s = .p ∨ s = .r) (hk : 1 ≤ k ∧ k ≤ 2) (hr : s = .r → k = 1)
    (hpos : s = .p → ∀ a ∈ t, 0 < a) (ht : t.Pairwise (· ≤ ·))
    (hf : Flat (encodePR k t)) :
    IsWeakAscentSeq (decodePR k t) ∧ Avoid s (decodePR k t) ∧
      ¬ (decodePR k t).Pairwise (· ≤ ·) := by
  have hcases : k = 1 ∨ k = 2 := by omega
  refine ⟨(weakAscentSeq_decodePR_iff hcases ht).2 hf.2.2, ?_, decodePR_nonmonotone hk.1⟩
  apply avoid_pr_of_form hs hk hr (pairwise_cons.mp (pairwise_shift t ht)).2 _ _
      ((noTriple_decodePR_iff k t).2 hf.2.1)
  · intro a ha
    obtain ⟨b, _, rfl⟩ := mem_map.mp ha
    exact Nat.succ_pos b
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    have := hpos h b hb
    omega

private theorem nonmonotone_pr_form {s : Variant} {w : List ℕ} (hs : s = .p ∨ s = .r)
    (hw : IsWeakAscentSeq w) (hav : Avoid s w) (hn : ¬ w.Pairwise (· ≤ ·)) :
    ∃ k t, (1 ≤ k ∧ k ≤ 2) ∧ (s = .r → k = 1) ∧
      (s = .p → ∀ a ∈ t, 0 < a) ∧ t.Pairwise (· ≤ ·) ∧
      Flat (encodePR k t) ∧ w = decodePR k t := by
  obtain ⟨z, rfl⟩ := zero_cons_of_nonmonotone hw hn
  obtain ⟨u, v, rfl, hu, hpos, hsort⟩ := second_zero_decomp hav hn
  have hp : ∀ a ∈ u, 0 < a := fun a ha => hpos a (mem_append_left _ ha)
  have hq : ∀ a ∈ v, 0 < a := fun a ha => hpos a (mem_append_right _ ha)
  obtain ⟨k, hrep, hk, hk2, hr⟩ :=
    short_descent_prefix hs hw hav hp hu (pairwise_append.mp hsort).1
  have hcases : k = 1 ∨ k = 2 := by omega
  let t := v.map (· - 1)
  have ht : t.Pairwise (· ≤ ·) := (pairwise_append.mp hsort).2.1.map _
    (fun a b h => by omega)
  have hd : 0 :: (u ++ 0 :: v) = decodePR k t := by
    simp [decodePR, descentPrefix, t, shift_unshift hq, hrep, append_assoc]
  refine ⟨k, t, ⟨hk, hk2⟩, hr, ?_, ht, ⟨pairwise_encodePR k ht, ?_, ?_⟩, hd⟩
  · intro hs' a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    have hb2 : 2 ≤ b := by
      apply p_suffix_ge_two (hs' ▸ hav) _ hq hb
      rw [hrep]
      simp [mem_replicate, show k ≠ 0 by omega]
    omega
  · exact (noTriple_decodePR_iff k t).1 (hd ▸ hav.noTriple)
  · exact (weakAscentSeq_decodePR_iff hcases ht).1 (hd ▸ hw)

private theorem encodePR_eq {s : Variant} {k l : ℕ} {t u : List ℕ}
    (hs : s = .p ∨ s = .r) (hk : 1 ≤ k ∧ k ≤ 2) (hl : 1 ≤ l ∧ l ≤ 2)
    (hrk : s = .r → k = 1) (hrl : s = .r → l = 1)
    (ht : s = .p → ∀ a ∈ t, 0 < a) (hu : s = .p → ∀ a ∈ u, 0 < a)
    (he : encodePR k t = encodePR l u) : k = l ∧ t = u := by
  by_cases hkl : k = l
  · subst l
    exact ⟨rfl, append_cancel_left he⟩
  · rcases hs with rfl | rfl
    · have hcases : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h : t = 0 :: u := by simpa [encodePR, replicate_succ] using he
        exact (Nat.lt_irrefl 0 (ht rfl 0 (by simp [h]))).elim
      · have h : u = 0 :: t := by simpa [encodePR, replicate_succ] using he.symm
        exact (Nat.lt_irrefl 0 (hu rfl 0 (by simp [h]))).elim
    · exact (hkl ((hrk rfl).trans (hrl rfl).symm)).elim

private theorem decodePR_eq {k l : ℕ} {t u : List ℕ}
    (hk : 1 ≤ k ∧ k ≤ 2) (hl : 1 ≤ l ∧ l ≤ 2)
    (he : decodePR k t = decodePR l u) : k = l ∧ t = u := by
  by_cases hkl : k = l
  · subst l
    have hm : t.map Nat.succ = u.map Nat.succ := append_cancel_left he
    have h := congrArg (List.map (· - 1)) hm
    exact ⟨rfl, by simpa [map_map, Function.comp_def] using h⟩
  · have hcases : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [decodePR, descentPrefix, replicate_succ] at he

private theorem encodePR_cover {s : Variant} {w : List ℕ} (hs : s = .p ∨ s = .r)
    (hw : Flat w) (hn : w ≠ []) :
    ∃ k t, (1 ≤ k ∧ k ≤ 2) ∧ (s = .r → k = 1) ∧
      (s = .p → ∀ a ∈ t, 0 < a) ∧ t.Pairwise (· ≤ ·) ∧ w = encodePR k t := by
  obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hn
  have ha : a = 0 := hw.2.2.1 (by simp)
  subst a
  have hp := (pairwise_cons.mp hw.1).2
  rcases hs with rfl | rfl
  · cases u with
    | nil => exact ⟨1, [], by decide, by simp, by simp, by simp, rfl⟩
    | cons b t =>
      cases b with
      | zero =>
        refine ⟨2, t, by decide, by simp, ?_, (pairwise_cons.mp hp).2, rfl⟩
        intro _ a ha
        by_contra! hn
        have h : a = 0 := by omega
        subst a
        exact hw.2.1 (((singleton_sublist.mpr ha).cons_cons 0).cons_cons 0)
      | succ b =>
        refine ⟨1, b.succ :: t, by decide, by simp, ?_, hp, rfl⟩
        intro _ a ha
        rcases mem_cons.mp ha with rfl | ha
        · exact Nat.succ_pos _
        · exact (Nat.succ_pos b).trans_le ((pairwise_cons.mp hp).1 _ ha)
  · exact ⟨1, u, by decide, by simp, by simp, hp, rfl⟩

private def flatWords (n : ℕ) : Set (List ℕ) := {w | w.length = n ∧ Flat w}

private def descentWords (s : Variant) (n : ℕ) : Set (List ℕ) :=
  {w | w.length = n ∧ IsWeakAscentSeq w ∧ Avoid s w ∧ ¬ w.Pairwise (· ≤ ·)}

private theorem descent_q_card (n : ℕ) (hn : 3 ≤ n) :
    (descentWords .q n).ncard = (flatWords (n - 2)).ncard := by
  symm
  apply Set.ncard_congr'
  let f (t : flatWords (n - 2)) : descentWords .q n := by
    obtain ⟨hlen, ht⟩ := t.property
    have he : (t : List ℕ) ≠ [] := by
      intro h
      simp [h] at hlen
      omega
    refine ⟨decodeQ t, ?_, decodeQ_spec ht he⟩
    simp [decodeQ, hlen]
    omega
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro t u h
    exact Subtype.ext (decodeQ_injective (congrArg Subtype.val h))
  · intro w
    obtain ⟨hw, hweak, hav, hnot⟩ := w.property
    obtain ⟨t, _, ht, he⟩ := nonmonotone_q_form hweak hav hnot
    have hl : t.length = n - 2 := by
      rw [he] at hw
      simp [decodeQ] at hw
      omega
    exact ⟨⟨t, hl, ht⟩, Subtype.ext he.symm⟩

private def prData (s : Variant) (m : ℕ) : Set (ℕ × List ℕ) :=
  {x | (1 ≤ x.1 ∧ x.1 ≤ 2) ∧ (s = .r → x.1 = 1) ∧
    (s = .p → ∀ a ∈ x.2, 0 < a) ∧ x.2.Pairwise (· ≤ ·) ∧ encodePR x.1 x.2 ∈ flatWords m}

private theorem length_decodePR (k : ℕ) (t : List ℕ) :
    (decodePR k t).length = (encodePR k t).length + 2 := by
  simp [decodePR, encodePR, descentPrefix]
  omega

private theorem descent_pr_card {s : Variant} (hs : s = .p ∨ s = .r) (n : ℕ) (hn : 3 ≤ n) :
    (descentWords s n).ncard = (flatWords (n - 2)).ncard := by
  let f (x : prData s (n - 2)) : flatWords (n - 2) :=
    ⟨encodePR x.val.1 x.val.2, x.property.2.2.2.2⟩
  let g (x : prData s (n - 2)) : descentWords s n := by
    obtain ⟨hk, hr, hp, ht, hlen, hf⟩ := x.property
    refine ⟨decodePR x.val.1 x.val.2, ?_, decodePR_spec hs hk hr hp ht hf⟩
    rw [length_decodePR, hlen]
    omega
  let ef : prData s (n - 2) ≃ flatWords (n - 2) := Equiv.ofBijective f ⟨by
    intro a b hab
    obtain ⟨hk, hr, hp, _, _⟩ := a.property
    obtain ⟨hk', hr', hp', _, _⟩ := b.property
    have hEq := congrArg Subtype.val hab
    obtain ⟨h₁, h₂⟩ := encodePR_eq hs hk hk' hr hr' hp hp' hEq
    exact Subtype.ext (Prod.ext h₁ h₂), by
    intro w
    obtain ⟨hl, hf⟩ := w.property
    have he : (w : List ℕ) ≠ [] := by
      intro h
      simp [h] at hl
      omega
    obtain ⟨k, t, hk, hr, hp, ht, heq⟩ := encodePR_cover hs hf he
    rw [heq] at hl hf
    exact ⟨⟨(k, t), hk, hr, hp, ht, hl, hf⟩, Subtype.ext heq.symm⟩⟩
  let eg : prData s (n - 2) ≃ descentWords s n := Equiv.ofBijective g ⟨by
    intro a b hab
    have hEq := congrArg Subtype.val hab
    obtain ⟨h₁, h₂⟩ := decodePR_eq a.property.1 b.property.1 hEq
    exact Subtype.ext (Prod.ext h₁ h₂), by
    intro w
    obtain ⟨hlen, hweak, hav, hnot⟩ := w.property
    obtain ⟨k, t, hk, hr, hp, ht, hf, he⟩ := nonmonotone_pr_form hs hweak hav hnot
    have hl : (encodePR k t).length = n - 2 := by
      rw [he, length_decodePR] at hlen
      omega
    exact ⟨⟨(k, t), hk, hr, hp, ht, hl, hf⟩, Subtype.ext he.symm⟩⟩
  exact Set.ncard_congr' (eg.symm.trans ef)

private theorem weakAscents_le_length_sub_one (w : List ℕ) : wordWeakAscents w ≤ w.length - 1 := by
  induction w with
  | nil => simp [wordWeakAscents]
  | cons a w ih =>
    cases w with
    | nil => simp [wordWeakAscents]
    | cons b w =>
      rw [wordWeakAscents]
      split <;> simp only [length_cons] at * <;> omega

private theorem weakAscentSeq_le_index {w : List ℕ} (hw : IsWeakAscentSeq w)
    (i : ℕ) (hi : i < w.length) : w[i]'hi ≤ i := by
  by_cases hz : i = 0
  · subst i
    simp [hw.1 hi]
  · have h := weakAscents_le_length_sub_one (w.take i)
    have h' := hw.2 i hi
    rw [length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at h
    omega

private theorem finite_fixed_length (n : ℕ) :
    {w : List ℕ | w.length = n ∧ IsWeakAscentSeq w}.Finite := by
  let s : Set (List ℕ) := {w | w.length = n ∧ IsWeakAscentSeq w}
  let f (w : s) (i : Fin n) : Fin n := by
    have h : i.val < w.val.length := w.property.1.symm ▸ i.isLt
    refine ⟨w.val[i.val]'h, ?_⟩
    exact (weakAscentSeq_le_index w.property.2 _ h).trans_lt i.isLt
  have : Finite s := Finite.of_injective f (by
    intro u v h
    apply Subtype.ext
    apply List.ext_getElem (u.property.1.trans v.property.1.symm)
    intro i hi _
    let j : Fin n := ⟨i, u.property.1 ▸ hi⟩
    exact congrArg (fun z : Fin n → Fin n => (z j).val) h)
  exact Set.toFinite s

private theorem avoiders_disjoint_union (s : Variant) (n : ℕ) :
    weakAscentAvoiders (patterns s) n = flatWords n ∪ descentWords s n := by
  ext w
  constructor
  · rintro ⟨hlen, hweak, hav⟩
    have hs := (avoid_iff s w).1 hav
    by_cases hpair : w.Pairwise (· ≤ ·)
    · exact Or.inl ⟨hlen, hpair, hs.noTriple, hweak⟩
    · exact Or.inr ⟨hlen, hweak, hs, hpair⟩
  · rintro (⟨hlen, hp, h0, hweak⟩ | ⟨hlen, hweak, hav, _⟩)
    · exact ⟨hlen, hweak, (avoid_iff s w).2 (avoid_of_pairwise hp h0)⟩
    · exact ⟨hlen, hweak, (avoid_iff s w).2 hav⟩

private theorem class86_card_split (s : Variant) (n : ℕ) (hn : 3 ≤ n) :
    (weakAscentAvoiders (patterns s) n).ncard =
      (flatWords n).ncard + (flatWords (n - 2)).ncard := by
  have hd : Disjoint (flatWords n) (descentWords s n) :=
    Set.disjoint_left.mpr (fun _ hw hd => hd.2.2.2 hw.2.1)
  have hf : (flatWords n).Finite := (finite_fixed_length n).subset
    (fun _ h => ⟨h.1, h.2.2.2⟩)
  have hg : (descentWords s n).Finite := (finite_fixed_length n).subset
    (fun _ h => ⟨h.1, h.2.1⟩)
  rw [avoiders_disjoint_union, Set.ncard_union_eq hd hf hg]
  cases s with
  | p => rw [descent_pr_card (Or.inl rfl) n hn]
  | q => rw [descent_q_card n hn]
  | r => rw [descent_pr_card (Or.inr rfl) n hn]

/-- Reconstruct a nondecreasing word from the multiplicities of successive letters. -/
private def ofMultiplicities : List ℕ → List ℕ
  | [] => []
  | m :: ms => replicate m 0 ++ (ofMultiplicities ms).map Nat.succ

private theorem length_ofMultiplicities (ms : List ℕ) :
    (ofMultiplicities ms).length = ms.sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [ofMultiplicities, ih]

private theorem pairwise_ofMultiplicities (ms : List ℕ) :
    (ofMultiplicities ms).Pairwise (· ≤ ·) := by
  induction ms with
  | nil => simp [ofMultiplicities]
  | cons m ms ih =>
    exact pairwise_encodePR m (pairwise_cons.mp (pairwise_shift (ofMultiplicities ms) ih)).2

private theorem count_ofMultiplicities (ms : List ℕ) (a : ℕ) :
    (ofMultiplicities ms).count a = ms.getD a 0 := by
  induction ms generalizing a with
  | nil => cases a <;> rfl
  | cons m ms ih =>
    cases a with
    | zero => simp [ofMultiplicities, count_zero_map_succ, List.getD]
    | succ a =>
      simp [ofMultiplicities, count_replicate, count_succ_map_succ, ih, List.getD]

private theorem lt_length_of_mem_ofMultiplicities {ms : List ℕ} {a : ℕ}
    (ha : a ∈ ofMultiplicities ms) : a < ms.length := by
  induction ms generalizing a with
  | nil => simp [ofMultiplicities] at ha
  | cons m ms ih =>
    rcases mem_append.mp ha with h | h
    · have h0 := eq_of_mem_replicate h
      simp [h0]
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp h
      exact Nat.succ_lt_succ (ih hb)

private def multiplicities (n : ℕ) (w : List ℕ) : List ℕ := (List.range n).map fun a => w.count a

private theorem length_multiplicities (n : ℕ) (w : List ℕ) : (multiplicities n w).length = n := by
  simp [multiplicities]

private theorem count_getD_multiplicities {n : ℕ} (w : List ℕ) {a : ℕ} (ha : a < n) :
    (multiplicities n w).getD a 0 = w.count a := by
  rw [List.getD_eq_getElem _ _ (by simpa only [length_multiplicities] using ha)]
  simp [multiplicities]

private theorem ofMultiplicities_multiplicities {n w}
    (hw : w.Pairwise (· ≤ ·)) (hbound : ∀ a ∈ w, a < n) :
    ofMultiplicities (multiplicities n w) = w := by
  apply List.Perm.eq_of_pairwise' (pairwise_ofMultiplicities _) hw
  apply List.perm_iff_count.mpr
  intro a
  by_cases ha : a < n
  · exact (count_ofMultiplicities _ _).trans (count_getD_multiplicities _ ha)
  · have hl : a ∉ ofMultiplicities (multiplicities n w) := fun h =>
      ha (by simpa only [length_multiplicities] using lt_length_of_mem_ofMultiplicities h)
    have hr : a ∉ w := fun h => ha (hbound a h)
    rw [count_eq_zero_of_not_mem hl, count_eq_zero_of_not_mem hr]

private theorem multiplicities_ofMultiplicities (ms : List ℕ) :
    multiplicities ms.length (ofMultiplicities ms) = ms := by
  apply List.ext_getElem (length_multiplicities _ _)
  intro i h₁ h₂
  have h := count_getD_multiplicities (ofMultiplicities ms) h₂
  rw [count_ofMultiplicities] at h
  simpa only [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using h

private theorem ofMultiplicities_append (a b : List ℕ) :
    ofMultiplicities (a ++ b) =
      ofMultiplicities a ++ (ofMultiplicities b).map (· + a.length) := by
  induction a with
  | nil => simp [ofMultiplicities]
  | cons x a ih =>
    simp [ofMultiplicities, ih, map_append, map_map, Function.comp_def, append_assoc,
      Nat.succ_eq_add_one, Nat.add_assoc]

private theorem getElem_lt_iff_left_length {xs ys : List ℕ} {b i : ℕ}
    (hi : i < (xs ++ ys).length) (hx : ∀ x ∈ xs, x < b) (hy : ∀ y ∈ ys, b ≤ y) :
    (xs ++ ys)[i]'hi < b ↔ i < xs.length := by
  constructor
  · intro h
    by_contra! hn
    rw [getElem_append_right hn] at h
    have hj : i - xs.length < ys.length := by
      simp only [length_append] at hi
      omega
    have h' := hy (ys[i - xs.length]'hj) (getElem_mem hj)
    omega
  · intro h
    rw [getElem_append_left h]
    exact hx _ (getElem_mem h)

private theorem ofMultiplicities_index_iff (ms : List ℕ)
    (hLen : (ofMultiplicities ms).length = ms.length) :
    (∀ i (hi : i < (ofMultiplicities ms).length), (ofMultiplicities ms)[i]'hi ≤ i) ↔
      ∀ i < ms.length, i + 1 ≤ (ms.take (i + 1)).sum := by
  have at_index (i : ℕ) (hi : i < (ofMultiplicities ms).length) :
      (ofMultiplicities ms)[i]'hi ≤ i ↔ i + 1 ≤ (ms.take (i + 1)).sum := by
    have htake : (ms.take (i + 1)).length = i + 1 := by
      apply length_take_of_le
      omega
    let xs := ofMultiplicities (ms.take (i + 1))
    let ys := (ofMultiplicities (ms.drop (i + 1))).map (· + i + 1)
    have he : ofMultiplicities ms = xs ++ ys := by
      have h := ofMultiplicities_append (ms.take (i + 1)) (ms.drop (i + 1))
      rw [take_append_drop, htake] at h
      simpa [xs, ys, Nat.add_assoc] using h
    have hxs : ∀ a ∈ xs, a < i + 1 := by
      intro a ha
      simpa only [htake] using lt_length_of_mem_ofMultiplicities ha
    have hys : ∀ a ∈ ys, i + 1 ≤ a := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := mem_map.mp ha
      omega
    rw [getElem_of_eq he hi, ← Nat.lt_succ_iff,
      getElem_lt_iff_left_length (he ▸ hi) hxs hys]
    change i < (ofMultiplicities (ms.take (i + 1))).length ↔ _
    rw [length_ofMultiplicities]
    omega
  constructor
  · exact fun h i hi => (at_index i (hLen.symm ▸ hi)).1 (h _ _)
  · exact fun h i hi => (at_index i hi).2 (h i (hLen ▸ hi))

private def multiplicityWords (n : ℕ) : Set (List ℕ) :=
  {ms | ms.length = n ∧ ms.sum = n ∧ (∀ m ∈ ms, m ≤ 2) ∧
    ∀ i < ms.length, i + 1 ≤ (ms.take (i + 1)).sum}

private theorem flat_ofMultiplicities {n : ℕ} {ms : List ℕ} (h : ms ∈ multiplicityWords n) :
    ofMultiplicities ms ∈ flatWords n := by
  obtain ⟨hl, hs, hm, hp⟩ := h
  refine ⟨(length_ofMultiplicities ms).trans hs, pairwise_ofMultiplicities ms, ?_, ?_⟩
  · apply noTriple_iff_count.2
    intro a
    by_cases ha : a < ms.length
    · rw [count_ofMultiplicities, List.getD_eq_getElem _ _ ha]
      exact hm _ (getElem_mem ha)
    · rw [count_eq_zero_of_not_mem (fun h => ha (lt_length_of_mem_ofMultiplicities h))]
      decide
  · apply (weakAscentSeq_iff_index (pairwise_ofMultiplicities ms)).2
    have hLen := (length_ofMultiplicities ms).trans (hs.trans hl.symm)
    exact (ofMultiplicities_index_iff ms hLen).2 hp

private theorem multiplicities_of_flat {n : ℕ} {w : List ℕ} (hw : w ∈ flatWords n) :
    multiplicities n w ∈ multiplicityWords n := by
  obtain ⟨hl, hpair, hno, hweak⟩ := hw
  have hb : ∀ a ∈ w, a < n := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_iff_getElem.mp ha
    exact (weakAscentSeq_le_index hweak i hi).trans_lt (hl ▸ hi)
  have he := ofMultiplicities_multiplicities hpair hb
  refine ⟨length_multiplicities .., ?_, ?_, ?_⟩
  · rw [← length_ofMultiplicities, he, hl]
  · intro m hm
    obtain ⟨a, _, rfl⟩ := mem_map.mp hm
    exact noTriple_iff_count.1 hno a
  · have hlen : (ofMultiplicities (multiplicities n w)).length = (multiplicities n w).length := by
      rw [he, hl, length_multiplicities]
    apply (ofMultiplicities_index_iff _ hlen).1
    rw [he]
    exact (weakAscentSeq_iff_index hpair).1 hweak

private theorem flatWords_card_eq_multiplicityWords (n : ℕ) :
    (flatWords n).ncard = (multiplicityWords n).ncard := by
  apply Set.ncard_congr'
  refine {
    toFun := fun w => ⟨multiplicities n w, multiplicities_of_flat w.property⟩
    invFun := fun ms => ⟨ofMultiplicities ms, flat_ofMultiplicities ms.property⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro w
    apply Subtype.ext
    apply ofMultiplicities_multiplicities w.property.2.1
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_iff_getElem.mp ha
    exact (weakAscentSeq_le_index w.property.2.2.2 i hi).trans_lt (w.property.1 ▸ hi)
  · intro ms
    apply Subtype.ext
    change multiplicities n (ofMultiplicities ms.val) = ms.val
    exact (congrArg (fun k => multiplicities k (ofMultiplicities ms.val))
      ms.property.1.symm).trans (multiplicities_ofMultiplicities ms.val)

private def PrefixOK (xs : List ℕ) : Prop :=
  ∀ i ≤ xs.length, i ≤ (xs.take i).sum

private theorem prefixOK_iff (xs : List ℕ) :
    PrefixOK xs ↔ ∀ i < xs.length, i + 1 ≤ (xs.take (i + 1)).sum := by
  constructor
  · intro h i hi
    exact h (i + 1) (by omega)
  · intro h i hi
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact h i (by omega)

private theorem mem_multiplicityWords_iff {n : ℕ} {xs : List ℕ} :
    xs ∈ multiplicityWords n ↔
      xs.length = n ∧ xs.sum = n ∧ (∀ a ∈ xs, a ≤ 2) ∧ PrefixOK xs := by
  unfold multiplicityWords
  exact and_congr_right' (and_congr_right' (and_congr_right' (prefixOK_iff xs).symm))

private theorem finite_multiplicityWords (n : ℕ) : (multiplicityWords n).Finite := by
  let f (xs : multiplicityWords n) (i : Fin n) : Fin 3 := by
    have hi : i.val < xs.val.length := xs.property.1.symm ▸ i.isLt
    have h := xs.property.2.2.1 _ (getElem_mem hi)
    exact ⟨xs.val[i.val]'hi, by omega⟩
  have : Finite (multiplicityWords n) := Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply List.ext_getElem (a.property.1.trans b.property.1.symm)
    intro i hi _
    let j : Fin n := ⟨i, a.property.1 ▸ hi⟩
    exact congrArg (fun k : Fin n → Fin 3 => (k j).val) h)
  exact Set.toFinite _

private theorem prefixOK_append_iff {xs ys : List ℕ} (hx : xs.sum = xs.length) :
    PrefixOK (xs ++ ys) ↔ PrefixOK xs ∧ PrefixOK ys := by
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by simp only [length_append]; omega)
      rwa [take_append_of_le_length hi] at h'
    · intro i hi
      have h' := h (xs.length + i) (by simp [hi])
      rw [take_length_add_append, sum_append, hx] at h'
      omega
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases h : i ≤ xs.length
    · rw [take_append_of_le_length h]
      exact h₁ i h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : xs.length ≤ i)
      have hj : j ≤ ys.length := by simpa using hi
      rw [take_length_add_append, sum_append, hx]
      exact Nat.add_le_add_left (h₂ j hj) _

private theorem prefixOK_firstReturn {xs : List ℕ} (hx : PrefixOK xs)
    (hs : xs.sum = xs.length) : PrefixOK (2 :: (xs ++ [0])) := by
  intro i hi
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [take_succ_cons, sum_cons]
    by_cases h : i ≤ xs.length
    · rw [take_append_of_le_length h]
      have h' := hx i h
      omega
    · have he : i = (xs ++ [0]).length := by
        simp only [length_cons, length_append, length_nil] at hi ⊢
        omega
      rw [he, take_length, sum_append, hs]
      simp
      omega

private theorem flat_step_iff {xs : List ℕ} :
    1 :: xs ∈ multiplicityWords (xs.length + 1) ↔ xs ∈ multiplicityWords xs.length := by
  simp only [mem_multiplicityWords_iff, length_cons, sum_cons, mem_cons]
  constructor
  · rintro ⟨_, hsum, hletters, hp⟩
    refine ⟨trivial, by omega, fun a ha => hletters a (Or.inr ha), ?_⟩
    intro i hi
    have h := hp (i + 1) (by simp [hi])
    rw [take_succ_cons, sum_cons] at h
    omega
  · rintro ⟨_, hsum, hletters, hp⟩
    refine ⟨trivial, by omega, ?_, ?_⟩
    · intro a ha
      rcases ha with rfl | ha
      · decide
      · exact hletters a ha
    · intro i hi
      cases i with
      | zero => exact Nat.zero_le _
      | succ i =>
        rw [take_succ_cons, sum_cons]
        have h := hp i (by simpa only [length_cons, Nat.succ_le_succ_iff] using hi)
        omega

private theorem firstReturn_decomp {rs : List ℕ}
    (h : 2 :: rs ∈ multiplicityWords (rs.length + 1)) :
    ∃ u v, rs = u ++ 0 :: v ∧ u ∈ multiplicityWords u.length ∧ v ∈ multiplicityWords v.length := by
  obtain ⟨_, hs, hletters, hp⟩ := mem_multiplicityWords_iff.1 h
  rw [sum_cons] at hs
  have hbad : (rs.take rs.length).sum < rs.length := by
    rw [take_length]
    omega
  let ex : ∃ j, (rs.take j).sum < j := ⟨rs.length, hbad⟩
  let j := Nat.find ex
  have hj : (rs.take j).sum < j := Nat.find_spec ex
  have hjpos : 0 < j := by omega
  have hjle : j ≤ rs.length := Nat.find_min' ex hbad
  let k := j - 1
  have hkj : k + 1 = j := by dsimp [k]; omega
  have hklt : k < rs.length := by omega
  have before (i : ℕ) (hi : i < j) : i ≤ (rs.take i).sum :=
    Nat.le_of_not_gt (Nat.find_min ex hi)
  have hz : (rs.take k).sum = k ∧ rs[k] = 0 := by
    have h₁ := before k (by omega)
    have h₂ : (rs.take (k + 1)).sum < k + 1 := hkj ▸ hj
    rw [List.sum_take_succ rs k hklt] at h₂
    omega
  let u := rs.take k
  let v := rs.drop (k + 1)
  have hu : u.length = k := length_take_of_le (Nat.le_of_lt hklt)
  have he : rs = u ++ 0 :: v := by
    have ht := take_append_drop k rs
    rw [← getElem_cons_drop hklt, hz.2] at ht
    exact ht.symm
  have hup : PrefixOK u := by
    intro i hi
    have hi' : i ≤ k := hu ▸ hi
    change i ≤ ((rs.take k).take i).sum
    rw [take_take, Nat.min_eq_left hi']
    exact before i (by omega)
  have hsu : u.sum = u.length := hz.1.trans hu.symm
  have hfull : 2 :: rs = (2 :: (u ++ [0])) ++ v := by
    simp [he, append_assoc]
  have hpre : (2 :: (u ++ [0])).sum = (2 :: (u ++ [0])).length := by
    simp [hsu]
    omega
  have hvp : PrefixOK v := by
    rw [hfull] at hp
    exact (prefixOK_append_iff hpre).1 hp |>.2
  have hsv : v.sum = v.length := by
    rw [he, sum_append, sum_cons, length_append, length_cons, hsu] at hs
    omega
  have hl (a : ℕ) (ha : a ∈ rs) : a ≤ 2 := hletters a (mem_cons_of_mem _ ha)
  have hlu (a : ℕ) (ha : a ∈ u) : a ≤ 2 := hl a ((take_sublist _ _).subset ha)
  have hlv (a : ℕ) (ha : a ∈ v) : a ≤ 2 := hl a ((drop_sublist _ _).subset ha)
  exact ⟨u, v, he, mem_multiplicityWords_iff.2 ⟨rfl, hsu, hlu, hup⟩,
    mem_multiplicityWords_iff.2 ⟨rfl, hsv, hlv, hvp⟩⟩

private theorem firstReturn_eq {u v u' v' : List ℕ}
    (hu : u.sum = u.length) (hu' : u'.sum = u'.length)
    (hp : PrefixOK u) (hp' : PrefixOK u') (he : u ++ 0 :: v = u' ++ 0 :: v') :
    u = u' ∧ v = v' := by
  have no_lt {a b c d : List ℕ} (hs : a.sum = a.length) (hp : PrefixOK c)
      (h : a ++ 0 :: b = c ++ 0 :: d) (hlt : a.length < c.length) : False := by
    have ht := congrArg (fun xs : List ℕ => xs.take (a.length + 1)) h
    rw [take_length_add_append, take_append_of_le_length (by omega : a.length + 1 ≤ c.length)]
      at ht
    change a ++ [0] = c.take (a.length + 1) at ht
    have hsum := congrArg List.sum ht
    have hgood := hp (a.length + 1) (by omega)
    rw [sum_append, hs] at hsum
    simp only [sum_cons, sum_nil, add_zero] at hsum
    omega
  have hlen : u.length = u'.length := by
    have h₁ : ¬ u.length < u'.length := no_lt hu hp' he
    have h₂ : ¬ u'.length < u.length := no_lt hu' hp he.symm
    omega
  have hh := congrArg (List.take u.length) he
  have hl : (u ++ 0 :: v).take u.length = u := by
    rw [take_append_of_le_length (Nat.le_refl _), take_length]
  have hr : (u' ++ 0 :: v').take u.length = u' := by
    rw [take_append_of_le_length hlen.le, hlen, take_length]
  rw [hl, hr] at hh
  subst u'
  exact ⟨rfl, (List.cons.inj (append_cancel_left he)).2⟩

private theorem up_step_mem {k l : ℕ} {u v : List ℕ}
    (hu : u ∈ multiplicityWords k) (hv : v ∈ multiplicityWords l) :
    2 :: (u ++ 0 :: v) ∈ multiplicityWords (k + l + 2) := by
  obtain ⟨hul, hus, hum, hup⟩ := mem_multiplicityWords_iff.1 hu
  obtain ⟨hvl, hvs, hvm, hvp⟩ := mem_multiplicityWords_iff.1 hv
  apply mem_multiplicityWords_iff.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [length_cons, length_append]
    omega
  · simp only [sum_cons, sum_append]
    omega
  · intro a ha
    rcases mem_cons.mp ha with rfl | ha
    · decide
    · rcases mem_append.mp ha with ha | ha
      · exact hum a ha
      · rcases mem_cons.mp ha with rfl | ha
        · decide
        · exact hvm a ha
  · have he : (2 :: (u ++ [0])).sum = (2 :: (u ++ [0])).length := by
      simp only [sum_cons, sum_append, sum_nil, length_cons, length_append, length_nil]
      omega
    have hp := (prefixOK_append_iff he).2 ⟨prefixOK_firstReturn hup (hus.trans hul.symm), hvp⟩
    simpa only [cons_append, append_assoc, singleton_append, nil_append] using hp

private abbrev multPieces (n : ℕ) : Type :=
  ↥(multiplicityWords n) ⊕ (Σ k : Fin n, ↥(multiplicityWords k.val) ×
    ↥(multiplicityWords (n - 1 - k.val)))

private def fromPieces (n : ℕ) : multPieces n → ↥(multiplicityWords (n + 1))
  | .inl w => ⟨1 :: w.val, by
      have hw := w.property
      have h := flat_step_iff.2 (show w.val ∈ multiplicityWords w.val.length from hw.1.symm ▸ hw)
      have he : w.val.length + 1 = n + 1 := congrArg (· + 1) hw.1
      exact (congrArg multiplicityWords he) ▸ h⟩
  | .inr ⟨k, u, v⟩ => ⟨2 :: (u.val ++ 0 :: v.val), by
      have h := up_step_mem u.property v.property
      have hlen : k.val + (n - 1 - k.val) + 2 = n + 1 := by have := k.isLt; omega
      exact hlen ▸ h⟩

private theorem fromPieces_injective (n : ℕ) : Function.Injective (fromPieces n) := by
  intro a b hab
  have h := congrArg Subtype.val hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have h₁ : a.val = b.val := (List.cons.inj h).2
      rw [Subtype.ext h₁]
    | inr b =>
      obtain ⟨j, u, v⟩ := b
      simp [fromPieces] at h
  | inr a =>
    obtain ⟨i, u, v⟩ := a
    cases b with
    | inl b => simp [fromPieces] at h
    | inr b =>
      obtain ⟨j, u', v'⟩ := b
      have hu := mem_multiplicityWords_iff.1 u.property
      have hu' := mem_multiplicityWords_iff.1 u'.property
      have he : u.val ++ 0 :: v.val = u'.val ++ 0 :: v'.val := (List.cons.inj h).2
      obtain ⟨h₁, h₂⟩ := firstReturn_eq (hu.2.1.trans hu.1.symm)
        (hu'.2.1.trans hu'.1.symm) hu.2.2.2 hu'.2.2.2 he
      have hij : i = j := Fin.ext (hu.1.symm.trans ((congrArg length h₁).trans hu'.1))
      subst j
      rw [show u = u' from Subtype.ext h₁, show v = v' from Subtype.ext h₂]

private theorem fromPieces_surjective (n : ℕ) : Function.Surjective (fromPieces n) := by
  intro w
  obtain ⟨l, hl⟩ := w
  obtain ⟨hlen, _, hm, hp⟩ := mem_multiplicityWords_iff.1 hl
  have hne : l ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have htlen : t.length = n := Nat.add_right_cancel hlen
  have h₁ : 1 ≤ a := by simpa using hp 1 (by simp)
  have h₂ : a ≤ 2 := hm _ (by simp)
  have hcases : a = 1 ∨ a = 2 := by omega
  rcases hcases with rfl | rfl
  · have h' : 1 :: t ∈ multiplicityWords (t.length + 1) := htlen.symm ▸ hl
    have ht : t ∈ multiplicityWords n := htlen ▸ flat_step_iff.1 h'
    exact ⟨.inl ⟨t, ht⟩, Subtype.ext rfl⟩
  · have h' : 2 :: t ∈ multiplicityWords (t.length + 1) := htlen.symm ▸ hl
    obtain ⟨u, v, h, hu, hv⟩ := firstReturn_decomp h'
    have hlen' : n = u.length + (v.length + 1) := by rw [← htlen, h, length_append, length_cons]
    let k : Fin n := ⟨u.length, by omega⟩
    have hv' : v ∈ multiplicityWords (n - 1 - k.val) := by
      have he : v.length = n - 1 - k.val := by dsimp [k]; omega
      exact he ▸ hv
    exact ⟨.inr ⟨k, ⟨u, hu⟩, ⟨v, hv'⟩⟩, Subtype.ext (congrArg (2 :: ·) h.symm)⟩

open scoped BigOperators in
private theorem multiplicityWords_card_succ (n : ℕ) :
    (multiplicityWords (n + 1)).ncard = (multiplicityWords n).ncard +
      ∑ k : Fin n, (multiplicityWords k.val).ncard * (multiplicityWords (n - 1 - k.val)).ncard := by
  let e := Equiv.ofBijective (fromPieces n) ⟨fromPieces_injective n, fromPieces_surjective n⟩
  have : Finite ↥(multiplicityWords n) := finite_multiplicityWords n
  have : ∀ k : Fin n, Finite (↥(multiplicityWords k.val) ×
      ↥(multiplicityWords (n - 1 - k.val))) := fun k => by
    have : Finite ↥(multiplicityWords k.val) := finite_multiplicityWords _
    have : Finite ↥(multiplicityWords (n - 1 - k.val)) := finite_multiplicityWords _
    infer_instance
  calc
    (multiplicityWords (n + 1)).ncard = Nat.card (multPieces n) := Nat.card_congr e.symm
    _ = _ := by
      simp only [multPieces, Nat.card_sum, Nat.card_sigma, Nat.card_prod, Nat.card_coe_set_eq]

private theorem multiplicityWords_card_eq_motzkin (n : ℕ) :
    (multiplicityWords n).ncard = motzkinNumber n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h : multiplicityWords 0 = {[]} := by
        ext w
        constructor
        · intro hw
          exact length_eq_zero_iff.mp hw.1
        · rintro rfl
          exact mem_multiplicityWords_iff.2 ⟨rfl, rfl, by simp, by simp [PrefixOK]⟩
      rw [h, Set.ncard_singleton, motzkinNumber_zero]
    | succ n =>
      rw [multiplicityWords_card_succ, motzkinNumber_succ, ih n (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hk := k.isLt
      rw [ih k.val (by omega), ih (n - 1 - k.val) (by omega)]

private theorem flatWords_card_eq_motzkin (n : ℕ) : (flatWords n).ncard = motzkinNumber n :=
  (flatWords_card_eq_multiplicityWords n).trans (multiplicityWords_card_eq_motzkin n)

private theorem class86_card (s : Variant) (n : ℕ) (hn : 3 ≤ n) :
    (weakAscentAvoiders (patterns s) n).ncard = motzkinNumber n + motzkinNumber (n - 2) := by
  rw [class86_card_split s n hn, flatWords_card_eq_motzkin, flatWords_card_eq_motzkin]

private theorem avoids000_iff_noTriple {w : List ℕ} :
    (¬ ContainsPattern w [0, 0, 0]) ↔ NoTriple w := by
  constructor
  · intro h a ha
    exact h (triplePattern_iff.mpr ⟨a, a, a, ha, by simp⟩)
  · intro h hp
    obtain ⟨a, b, c, hs, hc⟩ := triplePattern_iff.mp hp
    simp only [lt_self_iff_false, iff_false] at hc
    have hab : a = b := by omega
    have hac : a = c := by omega
    exact h (by simpa only [← hab, ← hac] using hs)

private def increasingWords (n : ℕ) : Set (List ℕ) :=
  {w | w.length = n ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·)}

private def increasingParking (n : ℕ) : Set (Fin n → Fin n) :=
  {f | IsParkingFunction n f ∧ Monotone f}

private def weakAscentPreference {n : ℕ} (w : List ℕ) (hw : w ∈ increasingWords n)
    (i : Fin n) : Fin n :=
  let hi : i.val < w.length := hw.1 ▸ i.isLt
  ⟨w[i.val]'hi, ((weakAscentSeq_iff_index hw.2.2).mp hw.2.1 _ hi).trans_lt i.isLt⟩

/-- A nondecreasing weak ascent word gives exactly a nondecreasing parking preference map. -/
private theorem increasingWords_card_eq_increasingParking (n : ℕ) :
    (increasingWords n).ncard = (increasingParking n).ncard := by
  apply Set.ncard_congr weakAscentPreference
  · intro w hw
    have hm : Monotone (weakAscentPreference w hw) := by
      intro i j hij
      rcases lt_or_eq_of_le hij with hij | rfl
      · exact (List.pairwise_iff_getElem.mp hw.2.2) i.val j.val
          (hw.1 ▸ i.isLt) (hw.1 ▸ j.isLt) hij
      · exact le_rfl
    exact ⟨(isParkingFunction_iff_le_id_of_monotone hm).mpr fun i =>
      (weakAscentSeq_iff_index hw.2.2).mp hw.2.1 _ (hw.1 ▸ i.isLt), hm⟩
  · intro u v hu hv he
    apply List.ext_getElem (hu.1.trans hv.1.symm)
    intro i hi _
    let j : Fin n := ⟨i, hu.1 ▸ hi⟩
    exact congrArg (fun f : Fin n → Fin n => (f j).val) he
  · intro f hf
    have hmono : Monotone f := hf.2
    have hle := (isParkingFunction_iff_le_id_of_monotone hmono).mp hf.1
    let w := List.ofFn fun i : Fin n => (f i).val
    have hlen : w.length = n := List.length_ofFn
    have hpair : w.Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij => hmono hij.le
    have hweak : IsWeakAscentSeq w := (weakAscentSeq_iff_index hpair).mpr fun i hi => by
      change (List.ofFn fun j : Fin n => (f j).val)[i] ≤ i
      rw [List.getElem_ofFn]
      exact hle ⟨i, hlen ▸ hi⟩
    refine ⟨w, ⟨hlen, hweak, hpair⟩, ?_⟩
    funext i
    apply Fin.ext
    change (List.ofFn fun j : Fin n => (f j).val)[i.val] = (f i).val
    rw [List.getElem_ofFn]

private theorem increasingWords_card_eq_catalan (n : ℕ) :
    (increasingWords n).ncard = catalan n := by
  obtain ⟨g, _, hg⟩ := exists_dyckWord_nondecreasing_parkingFunction_bijOn n
  have hg' : Set.BijOn g {w : DyckWord | w.semilength = n} (increasingParking n) := by
    convert hg using 2
    ext f
    simp [increasingParking]
  rw [increasingWords_card_eq_increasingParking, ← hg'.ncard_eq, ← Nat.card_coe_set_eq]
  change Nat.card {w : DyckWord // w.semilength = n} = catalan n
  rw [Nat.card_eq_fintype_card]
  exact DyckWord.card_dyckWord_semilength_eq_catalan n

end WeakAscentClass86

open WeakAscentClass86

/-- **Weakly increasing weak ascent sequences: Catalan and Motzkin counts.** Let $C_n$ denote the
Catalan numbers and $M_n$ the Motzkin numbers. For every natural number $n$, (i) the number of
weakly increasing weak ascent sequences of length $n$ is $C_n$, and (ii) the number of weakly
increasing weak ascent sequences of length $n$ that avoid the pattern $000$ is $M_n$.

At $n = 0$ both counts are $1$, from the empty sequence.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Proposition 1 (`integers-2025-A80-prop-1`). -/
public theorem weakAscent_weaklyIncreasing_card (n : ℕ) :
    {w : List ℕ | w.length = n ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·)}.ncard = catalan n ∧
      {w : List ℕ | w.length = n ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·) ∧
          ¬ ContainsPattern w [0, 0, 0]}.ncard = motzkinNumber n := by
  refine ⟨increasingWords_card_eq_catalan n, ?_⟩
  have he : {w : List ℕ | w.length = n ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·) ∧
      ¬ ContainsPattern w [0, 0, 0]} = flatWords n := by
    ext w
    change (_ ∧ _ ∧ _ ∧ ¬ ContainsPattern w [0, 0, 0]) ↔
      w.length = n ∧ w.Pairwise (· ≤ ·) ∧ NoTriple w ∧ IsWeakAscentSeq w
    rw [avoids000_iff_noTriple]
    exact ⟨fun ⟨hl, hw, hm, ha⟩ => ⟨hl, hm, ha, hw⟩,
      fun ⟨hl, hm, ha, hw⟩ => ⟨hl, hw, hm, ha⟩⟩
  rw [he, flatWords_card_eq_motzkin]

/-- **Motzkin counts for weak ascent sequences in Class 86.** Let $M_n$ denote the Motzkin
numbers. For every natural number $n \ge 3$, the number of weak ascent sequences of length $n$
avoiding every pattern in $\{000, 021, 101, 120\}$, the number avoiding every pattern in
$\{000, 021, 101, 102\}$ and the number avoiding every pattern in $\{000, 021, 110, 120\}$ are
each equal to $M_n + M_{n-2}$.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 4 (`integers-2025-A80-thm-4`). -/
public theorem weakAscent_class86_card_eq_motzkin (n : ℕ) (hn : 3 ≤ n) :
    (weakAscentAvoiders {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 2, 0]} n).ncard =
        motzkinNumber n + motzkinNumber (n - 2) ∧
      (weakAscentAvoiders {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 0, 2]} n).ncard =
        motzkinNumber n + motzkinNumber (n - 2) ∧
      (weakAscentAvoiders {[0, 0, 0], [0, 2, 1], [1, 1, 0], [1, 2, 0]} n).ncard =
        motzkinNumber n + motzkinNumber (n - 2) :=
  ⟨class86_card .p n hn, class86_card .q n hn, class86_card .r n hn⟩

end MetaMathlibExt
