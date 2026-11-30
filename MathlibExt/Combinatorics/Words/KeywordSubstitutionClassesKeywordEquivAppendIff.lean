/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.KeywordSubstitutionClasses
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Find

/-!
# Stability of keyword equivalence under concatenation

Keyword equivalence of binary words is preserved and reflected by appending a fixed word on
either side.

## References

* Erik Bates, Blan Morrison, Mason Rogers, Arianna Serafini and Anav Sood,
  *A New Combinatorial Interpretation of Partial Sums of m-Step Fibonacci Numbers*,
  Journal of Integer Sequences 28 (2025), Article 25.6.6 (arXiv `2503.11055v1`,
  Sections 2.1 and 3.2 for the definitions).
-/

namespace MetaMathlibExt
namespace keywordEquiv_append_iff

-- Reading position `k` of a concatenation from its left part.
private theorem append_left_val {A B : ℕ} (x : Fin A → Bool) (y : Fin B → Bool)
    (k : ℕ) (hk : k < A) (hN : k < A + B) :
    Fin.append x y ⟨k, hN⟩ = x ⟨k, hk⟩ := by
  have hcast : (⟨k, hN⟩ : Fin (A + B)) = Fin.castAdd B ⟨k, hk⟩ := Fin.ext (by simp)
  rw [hcast, Fin.append_left]

-- Reading position `k` of a concatenation from its right part.
private theorem append_right_val {A B : ℕ} (x : Fin A → Bool) (y : Fin B → Bool)
    (k : ℕ) (hk : A ≤ k) (hN : k < A + B) :
    Fin.append x y ⟨k, hN⟩ = y ⟨k - A, by omega⟩ := by
  have hcast : (⟨k, hN⟩ : Fin (A + B)) = Fin.natAdd A ⟨k - A, by omega⟩ := by
    apply Fin.ext
    simp
    omega
  rw [hcast, Fin.append_right]

-- A list of simple maps applied over a concatenation of index lists.
private theorem listApply_append {m n : ℕ} (a : Fin (m + 1) → Bool)
    (l₁ l₂ : List ℕ) (x : Fin n → Bool) :
    keywordListApply a (l₁ ++ l₂) x = keywordListApply a l₂ (keywordListApply a l₁ x) := by
  induction l₁ generalizing x with
  | nil => simp [keywordListApply_nil]
  | cons j l₁ ih => exact ih _

-- A one-element list of simple maps applies that map.
private theorem listApply_singleton {m n : ℕ} (a : Fin (m + 1) → Bool)
    (j : ℕ) (x : Fin n → Bool) :
    keywordListApply a [j] x = keywordSimpleMap a j x :=
  rfl

-- Every list of simple maps gives a keyword equivalence.
private theorem equiv_listApply_self {m n : ℕ} (a : Fin (m + 1) → Bool)
    (l : List ℕ) (x : Fin n → Bool) :
    KeywordEquiv a x (keywordListApply a l x) := by
  induction l generalizing x with
  | nil => rw [keywordListApply_nil]; exact Relation.ReflTransGen.refl
  | cons j l ih =>
    exact (Relation.ReflTransGen.single ⟨j, rfl⟩).trans (ih _)

-- Keyword equivalence is reachability by a list of simple maps.
private theorem equiv_iff_exists_list {m n : ℕ} (a : Fin (m + 1) → Bool)
    (x y : Fin n → Bool) :
    KeywordEquiv a x y ↔ ∃ l : List ℕ, keywordListApply a l x = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], keywordListApply_nil a x⟩
    | tail _ hstep ih =>
      obtain ⟨l, rfl⟩ := ih
      obtain ⟨i, hi⟩ := hstep
      exact ⟨l ++ [i], by rw [listApply_append, listApply_singleton, hi]⟩
  · rintro ⟨l, rfl⟩
    exact equiv_listApply_self a l x

-- A reaching list can be pruned to one acting completely, without growing.
private theorem exists_list_actsCompletely {m n : ℕ} (a : Fin (m + 1) → Bool)
    (x y : Fin n → Bool) (l : List ℕ) (h : keywordListApply a l x = y) :
    ∃ l' : List ℕ, keywordListApply a l' x = y ∧ KeywordActsCompletely a l' x ∧
      l'.length ≤ l.length := by
  induction l generalizing x with
  | nil =>
    rw [keywordListApply_nil] at h
    exact ⟨[], h, trivial, Nat.le_refl _⟩
  | cons j l ih =>
    obtain ⟨l', hl', hc', hlen'⟩ := ih _ h
    by_cases heq : keywordSimpleMap a j x = x
    · refine ⟨l', by rw [← heq]; exact hl', by rw [← heq]; exact hc', ?_⟩
      exact Nat.le_trans hlen' (Nat.le_succ _)
    · refine ⟨j :: l', hl', ⟨heq, hc'⟩, ?_⟩
      exact Nat.succ_le_succ hlen'

-- A shortest reaching list, which then acts completely.
private theorem exists_minimal_list {m n : ℕ} (a : Fin (m + 1) → Bool)
    (x y : Fin n → Bool) (h : KeywordEquiv a x y) :
    ∃ l : List ℕ, keywordListApply a l x = y ∧ KeywordActsCompletely a l x ∧
      ∀ l' : List ℕ, keywordListApply a l' x = y → l.length ≤ l'.length := by
  obtain ⟨l₀, hl₀⟩ := (equiv_iff_exists_list a x y).mp h
  obtain ⟨l₁, hl₁, hc₁, -⟩ := exists_list_actsCompletely a x y l₀ hl₀
  have hex : ∃ n, ∃ l, l.length = n ∧ keywordListApply a l x = y ∧
      KeywordActsCompletely a l x := ⟨l₁.length, l₁, rfl, hl₁, hc₁⟩
  classical
  have hL := Nat.find_spec hex
  obtain ⟨l, hllen, hl, hc⟩ := hL
  refine ⟨l, hl, hc, fun l' hl' => ?_⟩
  obtain ⟨l'', hl'', hc'', hlen''⟩ := exists_list_actsCompletely a x y l' hl'
  rw [hllen]
  exact le_trans (Nat.find_min' hex ⟨l'', rfl, hl'', hc''⟩) hlen''

-- A simple map is an involution.
private theorem simpleMap_apply_apply {m n : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (x : Fin n → Bool) :
    keywordSimpleMap a i (keywordSimpleMap a i x) = x := by
  by_cases h : KeywordApplicable a i x
  · obtain ⟨hin, h | h⟩ := h
    · have happ : KeywordApplicable a i (keywordSimpleMap a i x) := by
        refine ⟨hin, Or.inr fun t => ?_⟩
        have hwin : ∀ q : i + ↑t < n, i ≤ (⟨i + ↑t, q⟩ : Fin n).val ∧
            (⟨i + ↑t, q⟩ : Fin n).val ≤ i + m := by
          intro q
          have ht := t.isLt
          change i ≤ i + ↑t ∧ i + ↑t ≤ i + m
          omega
        rw [keywordSimpleMap_apply_of_applicable a i x ⟨hin, Or.inl h⟩,
          ite_eq_left (hwin _)]
        exact congrArg Bool.not (h t)
      funext j
      rw [keywordSimpleMap_apply_of_applicable _ _ _ happ,
        keywordSimpleMap_apply_of_applicable _ _ _ ⟨hin, Or.inl h⟩]
      split_ifs with hwin
      · simp
      · rfl
    · have happ : KeywordApplicable a i (keywordSimpleMap a i x) := by
        refine ⟨hin, Or.inl fun t => ?_⟩
        have hwin : ∀ q : i + ↑t < n, i ≤ (⟨i + ↑t, q⟩ : Fin n).val ∧
            (⟨i + ↑t, q⟩ : Fin n).val ≤ i + m := by
          intro q
          have ht := t.isLt
          change i ≤ i + ↑t ∧ i + ↑t ≤ i + m
          omega
        rw [keywordSimpleMap_apply_of_applicable a i x ⟨hin, Or.inr h⟩,
          ite_eq_left (hwin _)]
        exact (congrArg Bool.not (h t)).trans (Bool.not_not _)
      funext j
      rw [keywordSimpleMap_apply_of_applicable _ _ _ happ,
        keywordSimpleMap_apply_of_applicable _ _ _ ⟨hin, Or.inr h⟩]
      split_ifs with hwin
      · simp
      · rfl
  · rw [keywordSimpleMap_of_not_applicable a i x h,
      keywordSimpleMap_of_not_applicable a i x h]

-- Complete action on a concatenation restricts to the first part.
private theorem actsCompletely_append_left {m n : ℕ} (a : Fin (m + 1) → Bool)
    (l₁ l₂ : List ℕ) (x : Fin n → Bool)
    (h : KeywordActsCompletely a (l₁ ++ l₂) x) :
    KeywordActsCompletely a l₁ x := by
  induction l₁ generalizing x with
  | nil => trivial
  | cons j l₁ ih =>
    obtain ⟨hne, hc⟩ := h
    exact ⟨hne, ih _ hc⟩

-- Complete action on a concatenation restricts to the second part.
private theorem actsCompletely_append_right {m n : ℕ} (a : Fin (m + 1) → Bool)
    (l₁ l₂ : List ℕ) (x : Fin n → Bool)
    (h : KeywordActsCompletely a (l₁ ++ l₂) x) :
    KeywordActsCompletely a l₂ (keywordListApply a l₁ x) := by
  induction l₁ generalizing x with
  | nil => exact h
  | cons j l₁ ih =>
    obtain ⟨-, hc⟩ := h
    exact ih _ hc

-- Replacing a commuting pair around a middle list preserves the result.
private theorem listApply_replace_pair {m n : ℕ} (a : Fin (m + 1) → Bool)
    (P M S : List ℕ) (i : ℕ) (x : Fin n → Bool)
    (hcomm : ∀ y : Fin n → Bool, keywordSimpleMap a i (keywordListApply a M y) =
      keywordListApply a M (keywordSimpleMap a i y)) :
    keywordListApply a (P ++ ([i] ++ M ++ [i]) ++ S) x =
      keywordListApply a (P ++ M ++ S) x := by
  simp only [← List.append_assoc, listApply_append, listApply_singleton, hcomm,
    simpleMap_apply_apply]

-- Splitting a list at the first occurrence of an entry.
private theorem exists_cons_split (l : List ℕ) (j : ℕ) (h : j ∈ l) :
    ∃ Ψ A : List ℕ, l = Ψ ++ [j] ++ A ∧ j ∉ Ψ := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases haj : a = j
    · subst haj
      exact ⟨[], l, rfl, by simp⟩
    · have hjl : j ∈ l := by
        rcases List.mem_cons.mp h with rfl | hjl
        · exact absurd rfl haj
        · exact hjl
      obtain ⟨Ψ, A, rfl, hnΨ⟩ := ih hjl
      refine ⟨a :: Ψ, A, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => haj e.symm, hnΨ⟩

-- Splitting a list at its first two occurrences of an entry.
private theorem exists_pair_split (l : List ℕ) (j : ℕ) (h : 2 ≤ l.count j) :
    ∃ Ψ Φ A : List ℕ, l = Ψ ++ ([j] ++ Φ ++ [j]) ++ A ∧ j ∉ Ψ ∧ j ∉ Φ := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases haj : a = j
    · subst haj
      have h2 : List.count a (a :: l) = List.count a l + 1 := by
        rw [List.count_cons]
        simp
      rw [h2] at h
      have hmem : a ∈ l := List.count_pos_iff.mp (by omega)
      obtain ⟨Ψ, A, rfl, hnΨ⟩ := exists_cons_split l a hmem
      exact ⟨[], Ψ, A, rfl, by simp, hnΨ⟩
    · simp only [List.count_cons, beq_iff_eq, haj, ite_false, Nat.add_zero] at h
      obtain ⟨Ψ, Φ, A, rfl, hnΨ, hnΦ⟩ := ih h
      refine ⟨a :: Ψ, Φ, A, rfl, ?_, hnΦ⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => haj e.symm, hnΨ⟩

-- A simple map that changes its word is applicable.
private theorem applicable_of_ne {m n : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (x : Fin n → Bool) (h : keywordSimpleMap a i x ≠ x) :
    KeywordApplicable a i x := by
  by_contra h'
  exact h (keywordSimpleMap_of_not_applicable a i x h')

-- Parity of a count incremented on a condition.
private theorem odd_if_add (c : Prop) [Decidable c] (t : ℕ) :
    Odd ((if c then 1 else 0) + t) ↔ (c ↔ ¬ Odd t) := by
  have ho : ∀ s : ℕ, Odd (1 + s) ↔ ¬ Odd s := by
    intro s
    constructor
    · rintro ⟨k, hk⟩ ⟨l, hl⟩; omega
    · intro h
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
  by_cases hc : c <;> simp [hc, ho]

-- A letter after a completely acting list is negated exactly when an odd number of
-- indices in the list touch it.
private theorem listApply_letter {m N : ℕ} (a : Fin (m + 1) → Bool)
    (l : List ℕ) (x : Fin N → Bool) (hc : KeywordActsCompletely a l x) (p : Fin N) :
    keywordListApply a l x p =
      (x p ^^ decide (Odd (l.countP (fun j => decide (j ≤ p.val ∧ p.val ≤ j + m))))) := by
  induction l generalizing x with
  | nil =>
    change x p = _
    simp
  | cons j l ih =>
    obtain ⟨hne, hct⟩ := hc
    have happ : KeywordApplicable a j x := applicable_of_ne a j x hne
    have hφ : keywordSimpleMap a j x p =
        (x p ^^ decide (j ≤ p.val ∧ p.val ≤ j + m)) := by
      rw [keywordSimpleMap_apply_of_applicable a j x happ]
      by_cases hcond : j ≤ p.val ∧ p.val ≤ j + m
      · simp [hcond]
      · simp [hcond]
    have hcount : (j :: l).countP (fun j => decide (j ≤ p.val ∧ p.val ≤ j + m)) =
        (if j ≤ p.val ∧ p.val ≤ j + m then 1 else 0) +
          l.countP (fun j => decide (j ≤ p.val ∧ p.val ≤ j + m)) := by
      simp only [List.countP_cons]
      by_cases hcond : j ≤ p.val ∧ p.val ≤ j + m
      · simp [hcond]; omega
      · simp [hcond]
    change keywordListApply a l (keywordSimpleMap a j x) p = _
    rw [ih _ hct, hφ, hcount, Bool.xor_assoc]
    congr 1
    simp only [odd_if_add]
    by_cases hcond : j ≤ p.val ∧ p.val ≤ j + m
    · by_cases ho : Odd (l.countP (fun j => decide (j ≤ p.val ∧ p.val ≤ j + m)))
      · simp only [hcond, ho]; decide
      · simp only [hcond, ho]; decide
    · by_cases ho : Odd (l.countP (fun j => decide (j ≤ p.val ∧ p.val ≤ j + m)))
      · simp only [hcond, ho]; decide
      · simp only [hcond, ho]; decide

-- An evenly occurring entry that occurs occurs at least twice.
private theorem two_le_count_of_even (l : List ℕ) (j : ℕ)
    (he : Even (l.count j)) (hm : j ∈ l) : 2 ≤ l.count j := by
  obtain ⟨t, ht⟩ := he
  have h1 : 0 < l.count j := List.count_pos_iff.mpr hm
  omega

-- Applicability says that the window reads the keyword, negated when `b` is `true`.
private theorem applicable_iff {m N : ℕ} (a : Fin (m + 1) → Bool) (i : ℕ)
    (x : Fin N → Bool) :
    KeywordApplicable a i x ↔ i + m < N ∧ ∃ b : Bool,
      ∀ (k : Fin N) (t : Fin (m + 1)), k.val = i + t.val → x k = (b ^^ a t) := by
  constructor
  · rintro ⟨hin, hw⟩
    refine ⟨hin, ?_⟩
    rcases hw with hw | hw
    · refine ⟨false, fun k t hk => ?_⟩
      rw [show k = ⟨i + t, by have := t.isLt; omega⟩ from Fin.ext hk]
      simpa only [Bool.false_xor] using hw t
    · refine ⟨true, fun k t hk => ?_⟩
      rw [show k = ⟨i + t, by have := t.isLt; omega⟩ from Fin.ext hk]
      simpa only [Bool.true_xor] using hw t
  · rintro ⟨hin, b, hw⟩
    refine ⟨hin, ?_⟩
    cases b
    · exact Or.inl fun t => by simpa only [Bool.false_xor] using hw _ t rfl
    · exact Or.inr fun t => by simpa only [Bool.true_xor] using hw _ t rfl

-- A simple map changes no letter outside its window.
private theorem simpleMap_outside {m N : ℕ} (a : Fin (m + 1) → Bool)
    (q : ℕ) (x : Fin N → Bool) (k : Fin N)
    (hk : ¬ (q ≤ k.val ∧ k.val ≤ q + m)) : keywordSimpleMap a q x k = x k := by
  by_cases h : KeywordApplicable a q x
  · rw [keywordSimpleMap_apply_of_applicable a q x h, ite_eq_right hk]
  · rw [keywordSimpleMap_of_not_applicable a q x h]

-- Applicability at one window survives a simple map at a disjoint window to its right.
private theorem applicable_of_disjoint_right {m N : ℕ} (a : Fin (m + 1) → Bool)
    (i q : ℕ) (h : i + m < q) (x : Fin N → Bool) :
    KeywordApplicable a i (keywordSimpleMap a q x) ↔ KeywordApplicable a i x := by
  rw [applicable_iff, applicable_iff]
  refine and_congr_right fun _ => exists_congr fun b => forall_congr' fun k =>
    forall_congr' fun t => imp_congr_right fun hk => ?_
  rw [simpleMap_outside a q x k (by have := t.isLt; omega)]

-- Applicability at one window survives a simple map at a disjoint window to its left.
private theorem applicable_of_disjoint_left {m N : ℕ} (a : Fin (m + 1) → Bool)
    (i q : ℕ) (h : i + m < q) (x : Fin N → Bool) :
    KeywordApplicable a q (keywordSimpleMap a i x) ↔ KeywordApplicable a q x := by
  rw [applicable_iff, applicable_iff]
  refine and_congr_right fun _ => exists_congr fun b => forall_congr' fun k =>
    forall_congr' fun t => imp_congr_right fun hk => ?_
  rw [simpleMap_outside a i x k (by have := t.isLt; omega)]

-- Simple maps at disjoint windows commute.
private theorem simpleMap_comm_of_disjoint {m N : ℕ} (a : Fin (m + 1) → Bool)
    (i q : ℕ) (h : i + m < q) (x : Fin N → Bool) :
    keywordSimpleMap a q (keywordSimpleMap a i x) =
      keywordSimpleMap a i (keywordSimpleMap a q x) := by
  have pi : KeywordApplicable a i (keywordSimpleMap a q x) ↔ KeywordApplicable a i x :=
    applicable_of_disjoint_right a i q h x
  have pq : KeywordApplicable a q (keywordSimpleMap a i x) ↔ KeywordApplicable a q x :=
    applicable_of_disjoint_left a i q h x
  by_cases hi : KeywordApplicable a i x <;> by_cases hq : KeywordApplicable a q x
  · funext k
    rw [keywordSimpleMap_apply_of_applicable _ _ _ (pq.mpr hq),
      keywordSimpleMap_apply_of_applicable _ _ _ (pi.mpr hi),
      keywordSimpleMap_apply_of_applicable _ _ _ hq,
      keywordSimpleMap_apply_of_applicable _ _ _ hi]
    by_cases hki : i ≤ k.val ∧ k.val ≤ i + m <;>
      by_cases hkq : q ≤ k.val ∧ k.val ≤ q + m
    · exfalso; omega
    · simp only [hki, hkq, and_true, ite_true, ite_false]
    · simp only [hki, hkq, and_true, ite_true, ite_false]
    · simp only [hki, hkq, ite_false]
  · rw [keywordSimpleMap_of_not_applicable a q _ (pq.not.mpr hq),
      keywordSimpleMap_of_not_applicable a q x hq]
  · rw [keywordSimpleMap_of_not_applicable a i _ (pi.not.mpr hi),
      keywordSimpleMap_of_not_applicable a i x hi]
  · rw [keywordSimpleMap_of_not_applicable a i x hi,
      keywordSimpleMap_of_not_applicable a q x hq,
      keywordSimpleMap_of_not_applicable a i x hi]

-- A simple map commutes with a list of simple maps strictly to its right.
private theorem simpleMap_comm_listApply {m N : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (l : List ℕ) (x : Fin N → Bool) (h : ∀ q ∈ l, i + m < q) :
    keywordListApply a l (keywordSimpleMap a i x) =
      keywordSimpleMap a i (keywordListApply a l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih =>
    have hq : i + m < q := h q (List.mem_cons.mpr (Or.inl rfl))
    have hl : ∀ q' ∈ l, i + m < q' :=
      fun q' hq' => h q' (List.mem_cons.mpr (Or.inr hq'))
    change keywordListApply a l (keywordSimpleMap a q (keywordSimpleMap a i x)) =
      keywordSimpleMap a i (keywordListApply a l (keywordSimpleMap a q x))
    rw [simpleMap_comm_of_disjoint a i q hq, ih _ hl]

-- An entry of a completely acting list fits its window in the word.
private theorem mem_acts_bound {m N : ℕ} (a : Fin (m + 1) → Bool)
    (F : List ℕ) (x : Fin N → Bool) (q : ℕ) (hmem : q ∈ F)
    (hcomp : KeywordActsCompletely a F x) : q + m < N := by
  obtain ⟨Ψ, A, rfl, -⟩ := exists_cons_split F q hmem
  rw [List.append_assoc] at hcomp
  have htail := actsCompletely_append_right a Ψ ([q] ++ A) x hcomp
  obtain ⟨hne, -⟩ := htail
  have happ := applicable_of_ne a q _ hne
  rw [applicable_iff] at happ
  exact happ.1

-- A non-commuting list around a simple map repeats its least entry evenly often.
private theorem even_count_min {m N : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (hi : i < N) (l : List ℕ) (hl : ∀ j ∈ l, i < j)
    (hcomm : (fun x : Fin N → Bool => keywordSimpleMap a i (keywordListApply a l x)) ≠
      fun x => keywordListApply a l (keywordSimpleMap a i x))
    (hacts : ∃ x : Fin N → Bool, KeywordActsCompletely a (i :: (l ++ [i])) x) :
    ∀ j ∈ l, (∀ j' ∈ l, j ≤ j') → Even (l.count j) := by
  intro j hj hmin
  have hij : i < j := hl j hj
  obtain ⟨x, hx⟩ := hacts
  have hx' : KeywordActsCompletely a (([i] ++ l) ++ [i]) x := hx
  obtain ⟨hnex, hrest⟩ := hx
  have happx : KeywordApplicable a i x := applicable_of_ne a i x hnex
  have hactl : KeywordActsCompletely a l (keywordSimpleMap a i x) :=
    actsCompletely_append_left a l [i] _ hrest
  have hactlast : keywordSimpleMap a i (keywordListApply a l (keywordSimpleMap a i x)) ≠
      keywordListApply a l (keywordSimpleMap a i x) := by
    have hsuf := actsCompletely_append_right a l [i] _ hrest
    obtain ⟨hne, -⟩ := hsuf
    exact hne
  set y := keywordListApply a l (keywordSimpleMap a i x) with hy
  have happy : KeywordApplicable a i y := applicable_of_ne a i y hactlast
  have hinter : j ≤ i + m := by
    by_contra hcon
    have hall : ∀ q ∈ l, i + m < q := by
      intro q hq
      have hle := hmin q hq
      omega
    apply hcomm
    exact funext fun x => (simpleMap_comm_listApply a i l x hall).symm
  have hjN : j + m < N := mem_acts_bound a l _ j hj hactl
  have hjN' : j < N := by omega
  have hval_i : (⟨i, hi⟩ : Fin N).val = i := rfl
  have hval_j : (⟨j, hjN'⟩ : Fin N).val = j := rfl
  have hpre : KeywordActsCompletely a ([i] ++ l) x :=
    actsCompletely_append_left a ([i] ++ l) [i] x hx'
  have hLHS : keywordListApply a ([i] ++ l) x = y := by
    rw [listApply_append, listApply_singleton]
  have h0 : l.countP (fun q => decide (q ≤ i ∧ i ≤ q + m)) = 0 := by
    rw [List.countP_eq_zero]
    intro q hq
    simp only [decide_eq_true_eq]
    have hqi := hl q hq
    omega
  have hcons : ([i] ++ l).countP (fun q => decide (q ≤ i ∧ i ≤ q + m)) =
      l.countP (fun q => decide (q ≤ i ∧ i ≤ q + m)) +
        (if decide (i ≤ i ∧ i ≤ i + m) = true then 1 else 0) :=
    List.countP_cons
  have hii : decide (i ≤ i ∧ i ≤ i + m) = true := decide_eq_true (by omega)
  have hcounti : ([i] ++ l).countP (fun q => decide (q ≤ i ∧ i ≤ q + m)) = 1 := by
    rw [hcons, h0, hii, ite_eq_left rfl]
  have hodd1 : decide (Odd (([i] ++ l).countP (fun q => decide (q ≤ i ∧ i ≤ q + m)))) =
      true := by
    rw [hcounti]
    exact decide_eq_true ⟨0, rfl⟩
  have hAi : y ⟨i, hi⟩ = (x ⟨i, hi⟩ ^^ true) := by
    have hletter := listApply_letter a ([i] ++ l) x hpre ⟨i, hi⟩
    rw [hval_i, hLHS, hodd1] at hletter
    exact hletter
  have htouch : ∀ k ∈ l, decide (k ≤ j ∧ j ≤ k + m) = decide (k = j) := by
    intro k hk
    by_cases hkj : k = j
    · have htrue : (j ≤ j ∧ j ≤ j + m) := by omega
      rw [hkj, decide_eq_true htrue, decide_eq_true rfl]
    · have hkj' : j < k := lt_of_le_of_ne (hmin k hk) (Ne.symm hkj)
      have h1 : ¬ (k ≤ j ∧ j ≤ k + m) := by omega
      simp [h1, hkj]
  have hcountj : l.countP (fun q => decide (q ≤ j ∧ j ≤ q + m)) = l.count j := by
    rw [List.count_eq_countP]
    refine List.countP_congr fun k hk => ?_
    simp only [htouch k hk, decide_eq_true_eq, beq_iff_eq]
  have hAj : y ⟨j, hjN'⟩ = ((!x ⟨j, hjN'⟩) ^^ decide (Odd (l.count j))) := by
    have hletter := listApply_letter a l (keywordSimpleMap a i x) hactl ⟨j, hjN'⟩
    have hphi : keywordSimpleMap a i x ⟨j, hjN'⟩ = !(x ⟨j, hjN'⟩) := by
      rw [keywordSimpleMap_apply_of_applicable a i x happx,
        ite_eq_left ⟨hij.le, hinter⟩]
    rw [hval_j, hcountj, hphi] at hletter
    exact hletter
  obtain ⟨-, bx, hbx⟩ := (applicable_iff a i x).mp happx
  obtain ⟨-, bd, hbd⟩ := (applicable_iff a i y).mp happy
  have hxi : x ⟨i, hi⟩ = (bx ^^ a ⟨0, by omega⟩) := hbx _ _ rfl
  have hxj : x ⟨j, hjN'⟩ = (bx ^^ a ⟨j - i, by omega⟩) :=
    hbx _ _ (by dsimp only; omega)
  have hyi : y ⟨i, hi⟩ = (bd ^^ a ⟨0, by omega⟩) := hbd _ _ rfl
  have hyj : y ⟨j, hjN'⟩ = (bd ^^ a ⟨j - i, by omega⟩) :=
    hbd _ _ (by dsimp only; omega)
  by_contra hcon
  rw [Nat.not_even_iff_odd] at hcon
  have hdec : decide (Odd (l.count j)) = true := decide_eq_true hcon
  rw [hdec] at hAj
  have key : ∀ (xi xj yi yj a0 a1 b d : Bool), xi = (b ^^ a0) → xj = (b ^^ a1) →
      yi = (d ^^ a0) → yj = (d ^^ a1) → yi = (xi ^^ true) → yj = ((!xj) ^^ true) →
      False := by
    decide
  exact key _ _ _ _ _ _ _ _ hxi hxj hyi hyj hAi hAj

-- An enclosing pair inside a shortest reaching list is impossible.
private theorem descent_aux {m N : ℕ} (a : Fin (m + 1) → Bool)
    (X Y : Fin N → Bool) (F : List ℕ)
    (hF : keywordListApply a F X = Y)
    (hmin : ∀ L : List ℕ, keywordListApply a L X = Y → F.length ≤ L.length)
    (hcomp : KeywordActsCompletely a F X) (k : ℕ) :
    ∀ (i : ℕ) (M A B : List ℕ), M.length < k →
      F = A ++ ([i] ++ M ++ [i]) ++ B → (∀ q ∈ M, i < q) → i < N → False := by
  induction k with
  | zero =>
    intro i M A B hlen _ _ _
    omega
  | succ k ih =>
    intro i M A B hlen hsplit hgt hiN
    have hleft : KeywordActsCompletely a (A ++ ([i] ++ M ++ [i])) X := by
      have h := hcomp
      rw [hsplit] at h
      exact actsCompletely_append_left a (A ++ ([i] ++ M ++ [i])) B X h
    have hmid : KeywordActsCompletely a ([i] ++ M ++ [i])
        (keywordListApply a A X) :=
      actsCompletely_append_right a A ([i] ++ M ++ [i]) X hleft
    have hnoncomm : (fun x : Fin N → Bool =>
          keywordSimpleMap a i (keywordListApply a M x)) ≠
        fun x => keywordListApply a M (keywordSimpleMap a i x) := by
      intro hcon
      have hcomm : ∀ y : Fin N → Bool,
          keywordSimpleMap a i (keywordListApply a M y) =
            keywordListApply a M (keywordSimpleMap a i y) :=
        fun y => congrFun hcon y
      have hrep := listApply_replace_pair a A M B i X hcomm
      have hshort : keywordListApply a (A ++ M ++ B) X = Y := by
        have hF' := hF
        rw [hsplit] at hF'
        rw [← hrep]
        exact hF'
      have hle := hmin (A ++ M ++ B) hshort
      have hlenlt : (A ++ M ++ B).length < F.length := by
        rw [hsplit]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      omega
    by_cases hM : M = []
    · subst hM
      apply hnoncomm
      exact funext fun x => rfl
    · obtain ⟨j, hjmem, hjmin⟩ :=
        Finset.exists_min_image M.toFinset id ((List.toFinset_nonempty_iff M).mpr hM)
      simp only [List.mem_toFinset, id] at hjmem hjmin
      have hij : i < j := hgt j hjmem
      have hmemF : j ∈ F := by
        rw [hsplit]
        simp only [List.mem_append]
        tauto
      have hjN : j + m < N := mem_acts_bound a F X j hmemF hcomp
      have hjN' : j < N := by omega
      have heven : Even (M.count j) :=
        even_count_min a i hiN M hgt hnoncomm ⟨_, hmid⟩ j hjmem hjmin
      have h2 : 2 ≤ M.count j := two_le_count_of_even M j heven hjmem
      obtain ⟨Ψ, Φ, A', hsplitM, hnΨ, hnΦ⟩ := exists_pair_split M j h2
      have hsplitF :
          F = (A ++ ([i] ++ Ψ)) ++ ([j] ++ Φ ++ [j]) ++ (A' ++ ([i] ++ B)) := by
        rw [hsplit, hsplitM]
        simp only [List.append_assoc]
      have hgtΦ : ∀ q ∈ Φ, j < q := by
        intro q hq
        have hqM : q ∈ M := by
          rw [hsplitM]
          simp only [List.mem_append]
          tauto
        have hle := hjmin q hqM
        have hne : q ≠ j := by
          intro heq
          apply hnΦ
          rw [← heq]
          exact hq
        omega
      have hlenΦ : Φ.length < k := by
        have hlenM : M.length ≥ Φ.length + 2 := by
          rw [hsplitM]
          simp only [List.length_append]
          have hsing : [j].length = 1 := by simp
          omega
        omega
      exact ih j Φ _ _ hlenΦ hsplitF hgtΦ hjN'

-- Applicability shifted past a fixed prefix.
private theorem applicable_append_left {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (w : Fin n' → Bool) (x : Fin n → Bool) :
    KeywordApplicable a (i + n') (Fin.append w x) ↔ KeywordApplicable a i x := by
  constructor
  · rintro ⟨hin, h | h⟩
    · refine ⟨by omega, Or.inl fun t => ?_⟩
      have hk : n' ≤ (i + n') + ↑t := by have := t.isLt; omega
      have heq : (i + n') + ↑t - n' = i + ↑t := by omega
      simpa only [append_right_val w x _ hk, heq] using h t
    · refine ⟨by omega, Or.inr fun t => ?_⟩
      have hk : n' ≤ (i + n') + ↑t := by have := t.isLt; omega
      have heq : (i + n') + ↑t - n' = i + ↑t := by omega
      simpa only [append_right_val w x _ hk, heq] using h t
  · rintro ⟨hin, h | h⟩
    · refine ⟨by omega, Or.inl fun t => ?_⟩
      have hk : n' ≤ (i + n') + ↑t := by have := t.isLt; omega
      have heq : (i + n') + ↑t - n' = i + ↑t := by omega
      simpa only [append_right_val w x _ hk, heq] using h t
    · refine ⟨by omega, Or.inr fun t => ?_⟩
      have hk : n' ≤ (i + n') + ↑t := by have := t.isLt; omega
      have heq : (i + n') + ↑t - n' = i + ↑t := by omega
      simpa only [append_right_val w x _ hk, heq] using h t

-- Reading a concatenation at an arbitrary index from its left part.
private theorem append_read_left {A B : ℕ} (x : Fin A → Bool) (y : Fin B → Bool)
    (k : Fin (A + B)) (hk : k.val < A) : Fin.append x y k = x ⟨k.val, hk⟩ := by
  change Fin.append x y ⟨k.val, k.isLt⟩ = _
  exact append_left_val x y _ hk _

-- Reading a concatenation at an arbitrary index from its right part.
private theorem append_read_right {A B : ℕ} (x : Fin A → Bool) (y : Fin B → Bool)
    (k : Fin (A + B)) (hk : A ≤ k.val) :
    Fin.append x y k = y ⟨k.val - A, by omega⟩ := by
  change Fin.append x y ⟨k.val, k.isLt⟩ = _
  exact append_right_val x y _ hk _

-- A simple map shifted past a fixed prefix acts on the suffix.
private theorem simpleMap_append_left {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (w : Fin n' → Bool) (x : Fin n → Bool) :
    keywordSimpleMap a (i + n') (Fin.append w x) =
      Fin.append w (keywordSimpleMap a i x) := by
  by_cases h : KeywordApplicable a i x
  · have happ : KeywordApplicable a (i + n') (Fin.append w x) :=
      (applicable_append_left a i w x).mpr h
    funext k
    rw [keywordSimpleMap_apply_of_applicable _ _ _ happ]
    by_cases hk : k.val < n'
    · have hout : ¬ ((i + n') ≤ k.val ∧ k.val ≤ (i + n') + m) := by omega
      rw [ite_eq_right hout, append_read_left w x k hk, append_read_left w _ k hk]
    · have hk' : n' ≤ k.val := by omega
      have hwin : ((i + n') ≤ k.val ∧ k.val ≤ (i + n') + m) ↔
          (i ≤ k.val - n' ∧ k.val - n' ≤ i + m) := by
        constructor <;> intro hh <;> omega
      rw [append_read_right w x k hk', append_read_right w _ k hk']
      simp only [hwin]
      rw [keywordSimpleMap_apply_of_applicable a i x h]
  · rw [keywordSimpleMap_of_not_applicable _ _ _ ((applicable_append_left a i w x).not.mpr h),
      keywordSimpleMap_of_not_applicable a i x h]

-- Applicability within the left part of a concatenation.
private theorem applicable_append_right {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (x : Fin n → Bool) (w : Fin n' → Bool) (hb : i + m < n) :
    KeywordApplicable a i (Fin.append x w) ↔ KeywordApplicable a i x := by
  constructor
  · rintro ⟨hin, h | h⟩
    · refine ⟨hb, Or.inl fun t => ?_⟩
      have hk : i + ↑t < n := by have := t.isLt; omega
      simpa only [append_left_val x w _ hk] using h t
    · refine ⟨hb, Or.inr fun t => ?_⟩
      have hk : i + ↑t < n := by have := t.isLt; omega
      simpa only [append_left_val x w _ hk] using h t
  · rintro ⟨hin, h | h⟩
    · refine ⟨by omega, Or.inl fun t => ?_⟩
      have hk : i + ↑t < n := by have := t.isLt; omega
      simpa only [append_left_val x w _ hk] using h t
    · refine ⟨by omega, Or.inr fun t => ?_⟩
      have hk : i + ↑t < n := by have := t.isLt; omega
      simpa only [append_left_val x w _ hk] using h t

-- A simple map within the left part acts on that part.
private theorem simpleMap_append_right {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (i : ℕ) (x : Fin n → Bool) (w : Fin n' → Bool) (hb : i + m < n) :
    keywordSimpleMap a i (Fin.append x w) =
      Fin.append (keywordSimpleMap a i x) w := by
  have happ : KeywordApplicable a i (Fin.append x w) ↔ KeywordApplicable a i x :=
    applicable_append_right a i x w hb
  by_cases h : KeywordApplicable a i x
  · have happ' : KeywordApplicable a i (Fin.append x w) := happ.mpr h
    funext k
    rw [keywordSimpleMap_apply_of_applicable _ _ _ happ']
    by_cases hk : k.val < n
    · rw [append_read_left x w k hk, append_read_left _ w k hk,
        keywordSimpleMap_apply_of_applicable a i x h]
    · have hk' : n ≤ k.val := by omega
      have hout : ¬ (i ≤ k.val ∧ k.val ≤ i + m) := by omega
      rw [ite_eq_right hout, append_read_right x w k hk', append_read_right _ w k hk']
  · rw [keywordSimpleMap_of_not_applicable _ _ _ (happ.not.mpr h),
      keywordSimpleMap_of_not_applicable a i x h]

-- Keyword equivalence is preserved by a fixed prefix.
private theorem equiv_append_left_of_equiv {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (x y : Fin n → Bool) (w : Fin n' → Bool) (h : KeywordEquiv a x y) :
    KeywordEquiv a (Fin.append w x) (Fin.append w y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    exact ih.trans (Relation.ReflTransGen.single ⟨i + n', by rw [simpleMap_append_left, hi]⟩)

-- Keyword equivalence is preserved by a fixed suffix.
private theorem equiv_append_right_of_equiv {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (x y : Fin n → Bool) (w : Fin n' → Bool) (h : KeywordEquiv a x y) :
    KeywordEquiv a (Fin.append x w) (Fin.append y w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    by_cases hb : i + m < n
    · exact ih.trans
        (Relation.ReflTransGen.single ⟨i, by rw [simpleMap_append_right _ _ _ _ hb, hi]⟩)
    · have hid : ∀ z : Fin n → Bool, keywordSimpleMap a i z = z := by
        intro z
        apply keywordSimpleMap_of_not_applicable
        rintro ⟨hin, _⟩
        exact hb hin
      rw [← hi, hid]
      exact ih

-- A fixed prefix reflects keyword equivalence.
private theorem equiv_of_equiv_append_left {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (u v : Fin n → Bool) (w : Fin n' → Bool)
    (h : KeywordEquiv a (Fin.append w u) (Fin.append w v)) :
    KeywordEquiv a u v := by
  obtain ⟨F, hF, hcomp, hmin⟩ := exists_minimal_list a _ _ h
  by_cases hall : ∀ i ∈ F, n' ≤ i
  · have hshift : ∀ (l : List ℕ) (x : Fin n → Bool), (∀ i ∈ l, n' ≤ i) →
        keywordListApply a l (Fin.append w x) =
          Fin.append w (keywordListApply a (l.map (· - n')) x) := by
      intro l x hl
      induction l generalizing x with
      | nil => rfl
      | cons j l ih =>
        have hj : n' ≤ j := hl j (List.mem_cons.mpr (Or.inl rfl))
        have hl' : ∀ i ∈ l, n' ≤ i := fun i hi => hl i (List.mem_cons.mpr (Or.inr hi))
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + n' := ⟨j - n', by omega⟩
        have hmap : (((j' + n') :: l).map (· - n')) = j' :: (l.map (· - n')) := by
          simp only [List.map_cons, Nat.add_sub_cancel]
        change keywordListApply a l (keywordSimpleMap a (j' + n') (Fin.append w x)) = _
        rw [simpleMap_append_left, hmap]
        exact ih _ hl'
    have hinj : ∀ (x y : Fin n → Bool), Fin.append w x = Fin.append w y → x = y := by
      intro x y hxy
      funext t
      have hcon := congrFun hxy (Fin.natAdd n' t)
      rwa [Fin.append_right, Fin.append_right] at hcon
    have hF' : keywordListApply a (F.map (· - n')) u = v :=
      hinj _ _ (by rw [← hshift F u hall, hF])
    exact (equiv_iff_exists_list a u v).mpr ⟨F.map (· - n'), hF'⟩
  · obtain ⟨q, hqmem, hq⟩ : ∃ q ∈ F, q < n' := by
      by_contra hcon
      apply hall
      intro i hi
      by_contra hi'
      exact hcon ⟨i, hi, by omega⟩
    have hFne : F ≠ [] := fun heq => by simp [heq] at hqmem
    obtain ⟨r, hrmem, hrmin⟩ :=
      Finset.exists_min_image F.toFinset id ((List.toFinset_nonempty_iff F).mpr hFne)
    simp only [List.mem_toFinset, id] at hrmem hrmin
    have hrN' : r < n' := lt_of_le_of_lt (hrmin q hqmem) hq
    have hrN : r < n' + n := by omega
    have hcount_even : Even (F.count r) := by
      have hletter := listApply_letter a F (Fin.append w u) hcomp ⟨r, hrN⟩
      rw [hF] at hletter
      have htouch : ∀ k ∈ F, decide (k ≤ r ∧ r ≤ k + m) = decide (k = r) := by
        intro k hk
        by_cases hkj : k = r
        · have htrue : (r ≤ r ∧ r ≤ r + m) := by omega
          rw [hkj, decide_eq_true htrue, decide_eq_true rfl]
        · have hkj' : r < k := lt_of_le_of_ne (hrmin k hk) (Ne.symm hkj)
          have h1 : ¬ (k ≤ r ∧ r ≤ k + m) := by omega
          simp [h1, hkj]
      have hcountF : F.countP (fun q => decide (q ≤ r ∧ r ≤ q + m)) = F.count r := by
        rw [List.count_eq_countP]
        refine List.countP_congr fun k hk => ?_
        simp only [htouch k hk, decide_eq_true_eq, beq_iff_eq]
      have hval : (⟨r, hrN⟩ : Fin (n' + n)).val = r := rfl
      rw [hval, hcountF] at hletter
      have hend : (Fin.append w v) ⟨r, hrN⟩ = (Fin.append w u) ⟨r, hrN⟩ := by
        rw [append_left_val w v r hrN' _, append_left_val w u r hrN' _]
      rw [hend] at hletter
      by_contra hcon
      rw [Nat.not_even_iff_odd] at hcon
      rw [decide_eq_true hcon] at hletter
      have key : ∀ (z : Bool), z = (z ^^ true) → False := by decide
      exact key _ hletter
    have h2 : 2 ≤ F.count r := two_le_count_of_even F r hcount_even hrmem
    obtain ⟨Ψ, Φ, A', hsplitF, _, hnΦ⟩ := exists_pair_split F r h2
    have hgtΦ : ∀ q ∈ Φ, r < q := by
      intro q hq
      have hqF : q ∈ F := by
        rw [hsplitF]
        simp only [List.mem_append]
        tauto
      have hle := hrmin q hqF
      have hne : q ≠ r := by
        intro heq
        apply hnΦ
        rw [← heq]
        exact hq
      omega
    exfalso
    exact descent_aux a _ _ F hF hmin hcomp (Φ.length + 1) r Φ Ψ A'
      (by omega) hsplitF hgtΦ hrN

-- Reversal of a word.
private def reverseWord {k : ℕ} (u : Fin k → Bool) (j : Fin k) := u j.rev

-- A substitution reverses to a substitution for the reversed keyword.
private theorem reverse_step {m N : ℕ} (a : Fin (m + 1) → Bool) (i : ℕ)
    (u : Fin N → Bool) (ha : KeywordApplicable a i u) :
    ∃ j, keywordSimpleMap (reverseWord a) j (reverseWord u) =
      reverseWord (keywordSimpleMap a i u) := by
  obtain ⟨hi, matchWindow⟩ := ha
  let j := N - (i + m + 1)
  have hj : j + m < N := by dsimp [j]; omega
  have bound {s : ℕ} (hs : s + m < N) (t : Fin (m + 1)) : s + t < N :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ t.isLt) s) hs
  -- Offset t in the reflected window came from offset t.rev in the original window.
  have index (t : Fin (m + 1)) :
      (⟨j + t, bound hj t⟩ : Fin N).rev = ⟨i + t.rev, bound hi t.rev⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, j]
    have := t.isLt
    omega
  have hb : KeywordApplicable (reverseWord a) j (reverseWord u) := by
    refine ⟨hj, ?_⟩
    rcases matchWindow with h | h
    · exact Or.inl fun t => by simpa only [reverseWord, index] using h t.rev
    · exact Or.inr fun t => by simpa only [reverseWord, index] using h t.rev
  refine ⟨j, ?_⟩
  funext k
  rw [keywordSimpleMap_apply_of_applicable _ _ _ hb]
  unfold reverseWord
  rw [keywordSimpleMap_apply_of_applicable _ _ _ ⟨hi, matchWindow⟩]
  have window : (j ≤ k.val ∧ k.val ≤ j + m) ↔ (i ≤ k.rev.val ∧ k.rev.val ≤ i + m) := by
    simp only [j, Fin.val_rev]
    have := k.isLt
    omega
  simp only [window]

-- Reversal is an involution.
private theorem reverseWord_involutive {k : ℕ} (u : Fin k → Bool) :
    reverseWord (reverseWord u) = u := by
  funext j
  simp [reverseWord]

-- Reversal of a concatenation, read pointwise at matching positions.
private theorem rev_append_pointwise {n n' : ℕ} (x : Fin n → Bool) (w : Fin n' → Bool)
    (k : Fin (n + n')) (j : Fin (n' + n)) (hjk : k.val = j.val) :
    reverseWord (Fin.append x w) k =
      Fin.append (reverseWord w) (reverseWord x) j := by
  simp only [reverseWord]
  by_cases hk : j.val < n'
  · have hrev_eq : k.rev.val = n + n' - (k.val + 1) := Fin.val_rev k
    have hrev : n ≤ k.rev.val := by omega
    have hLHS : (Fin.append x w) k.rev = w ⟨k.rev.val - n, by omega⟩ := by
      change (Fin.append x w) ⟨k.rev.val, k.rev.isLt⟩ = _
      exact append_right_val x w _ hrev _
    have hRHS : Fin.append (reverseWord w) (reverseWord x) j =
        w ⟨k.rev.val - n, by omega⟩ := by
      change Fin.append (reverseWord w) (reverseWord x) ⟨j.val, j.isLt⟩ = _
      rw [append_left_val _ _ _ hk _]
      change w (⟨j.val, hk⟩ : Fin n').rev = _
      congr 1
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp only
      omega
    rw [hLHS, hRHS]
  · have hk' : n' ≤ j.val := by omega
    have hrev_eq : k.rev.val = n + n' - (k.val + 1) := Fin.val_rev k
    have hrev : k.rev.val < n := by omega
    have hLHS : (Fin.append x w) k.rev = x ⟨k.rev.val, by omega⟩ := by
      change (Fin.append x w) ⟨k.rev.val, k.rev.isLt⟩ = _
      exact append_left_val x w _ hrev _
    have hRHS : Fin.append (reverseWord w) (reverseWord x) j =
        x ⟨k.rev.val, by omega⟩ := by
      change Fin.append (reverseWord w) (reverseWord x) ⟨j.val, j.isLt⟩ = _
      rw [append_right_val _ _ _ hk' _]
      change x (⟨j.val - n', by omega⟩ : Fin n).rev = _
      congr 1
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp only
      omega
    rw [hLHS, hRHS]

-- Keyword equivalence transports along a length equation.
private theorem keywordEquiv_cast {m N N' : ℕ} (B : Fin (m + 1) → Bool)
    (e : N = N') (X Y : Fin N → Bool) (X' Y' : Fin N' → Bool)
    (hX : ∀ j : Fin N', X' j = X ⟨j.val, by have h := j.isLt; omega⟩)
    (hY : ∀ j : Fin N', Y' j = Y ⟨j.val, by have h := j.isLt; omega⟩)
    (h : KeywordEquiv B X Y) : KeywordEquiv B X' Y' := by
  subst e
  have hXX : X' = X := funext fun j => (hX j).trans rfl
  have hYY : Y' = Y := funext fun j => (hY j).trans rfl
  rw [hXX, hYY]
  exact h

-- A single substitution reverses to a reversed equivalence.
private theorem reverse_single {m N : ℕ} (a : Fin (m + 1) → Bool)
    (x y : Fin N → Bool) (hstep : ∃ i, keywordSimpleMap a i x = y) :
    KeywordEquiv (reverseWord a) (reverseWord x) (reverseWord y) := by
  obtain ⟨i, hi⟩ := hstep
  by_cases heq : x = y
  · subst heq
    exact Relation.ReflTransGen.refl
  · have hne : keywordSimpleMap a i x ≠ x := by
      intro he
      apply heq
      rw [← hi, he]
    have happ := applicable_of_ne a i x hne
    obtain ⟨j, hj⟩ := reverse_step a i x happ
    exact Relation.ReflTransGen.single ⟨j, by rw [hj, hi]⟩

-- Keyword equivalence is preserved by reversal.
private theorem keywordEquiv_reverse {m N : ℕ} (a : Fin (m + 1) → Bool)
    (x y : Fin N → Bool) (h : KeywordEquiv a x y) :
    KeywordEquiv (reverseWord a) (reverseWord x) (reverseWord y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (reverse_single a _ _ hstep)

-- A fixed suffix reflects keyword equivalence.
private theorem equiv_of_equiv_append_right {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (u v : Fin n → Bool) (w : Fin n' → Bool)
    (h : KeywordEquiv a (Fin.append u w) (Fin.append v w)) :
    KeywordEquiv a u v := by
  have hrev := keywordEquiv_reverse a _ _ h
  have hX : ∀ j : Fin (n' + n), Fin.append (reverseWord w) (reverseWord u) j =
      reverseWord (Fin.append u w) ⟨j.val, by have h := j.isLt; omega⟩ :=
    fun j => (rev_append_pointwise u w ⟨j.val, by have h := j.isLt; omega⟩ j rfl).symm
  have hY : ∀ j : Fin (n' + n), Fin.append (reverseWord w) (reverseWord v) j =
      reverseWord (Fin.append v w) ⟨j.val, by have h := j.isLt; omega⟩ :=
    fun j => (rev_append_pointwise v w ⟨j.val, by have h := j.isLt; omega⟩ j rfl).symm
  have hcast := keywordEquiv_cast (reverseWord a) (Nat.add_comm n n') _ _ _ _ hX hY hrev
  have hmid := equiv_of_equiv_append_left (reverseWord a) _ _ _ hcast
  have hrev2 := keywordEquiv_reverse (reverseWord a) _ _ hmid
  rwa [reverseWord_involutive, reverseWord_involutive, reverseWord_involutive] at hrev2

end keywordEquiv_append_iff

open keywordEquiv_append_iff in
/-- **Keyword equivalence is stable under concatenation.** Let $a$ be a binary keyword, let $u$
and $v$ be binary words of length $n$, and let $w$ be a binary word of length $n'$. Writing $xy$
for the concatenation of words $x$ and $y$, we have $u \sim_a v$ if and only if
$uw \sim_a vw$, and $u \sim_a v$ if and only if $wu \sim_a wv$.

Source: Erik Bates, Blan Morrison, Mason Rogers, Arianna Serafini and Anav Sood,
*A New Combinatorial Interpretation of Partial Sums of m-Step Fibonacci Numbers*,
Journal of Integer Sequences 28 (2025), Article 25.6.6, Lemma 6
(`jis-2025-25.6.6-lem-6`). -/
public theorem keywordEquiv_append_iff {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (u v : Fin n → Bool) (w : Fin n' → Bool) :
    (KeywordEquiv a u v ↔ KeywordEquiv a (Fin.append u w) (Fin.append v w)) ∧
      (KeywordEquiv a u v ↔ KeywordEquiv a (Fin.append w u) (Fin.append w v)) := by
  exact ⟨⟨equiv_append_right_of_equiv a u v w, equiv_of_equiv_append_right a u v w⟩,
    ⟨equiv_append_left_of_equiv a u v w, equiv_of_equiv_append_left a u v w⟩⟩

end MetaMathlibExt
