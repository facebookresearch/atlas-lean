/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Combinatorics.Lists.RaneyCycleLemma
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Parking functions with an initial run of descents

Cut after the first `k` preferences. Require the first block to decrease strictly and the
second to increase weakly, without comparing their boundary. The blocks are a subset and
a multiset of preferences. Rotating their combined multiplicities on `n + 1` slots gives
exactly one parking representative by Raney's cycle lemma. Splitting on the boundary then
recovers the count with the exact descent set.
-/

namespace MetaMathlibExt.InitialDescents

open Finset

-- The extra slot will be empty in the unique parking rotation.
private abbrev Slot (n : ℕ) := Fin (n + 1)
private abbrev Code (n k : ℕ) := ↥((univ : Finset (Slot n)).powersetCard k) × Sym (Slot n) (n - k)
private def content {n k} (c : Code n k) := c.1.val.val + (c.2 : Multiset (Slot n))
private def Fit {n k} (c : Code n k) := ∀ t ≤ n, t ≤ ((content c).filter (fun x ↦ x.val < t)).card
private def delta {n k} (c : Code n k) := List.ofFn fun i ↦ ((content c).count i : ℤ) - 1

private lemma content_card {n k} (c : Code n k) (hk : k ≤ n) : (content c).card = n := by
  simp only [content, Multiset.card_add, ← Finset.card_def, (mem_powersetCard.mp c.1.property).2,
    Sym.card_coe]; omega

private lemma delta_take {n k} (c : Code n k) (t : ℕ) (h : t ≤ n + 1) :
    ((delta c).take t).sum = (((content c).filter (fun x ↦ x.val < t)).card : ℤ) - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < (delta c).length := by rw [delta, List.length_ofFn]; omega
    rw [List.take_succ_eq_append_getElem ht, List.sum_append, ih (by omega)]
    have add (l : Multiset (Slot n)) : (l.filter (fun x ↦ x.val < t + 1)).card =
        (l.filter (fun x ↦ x.val < t)).card + l.count ⟨t, by omega⟩ := by
      induction l using Multiset.induction_on with
      | empty => simp
      | cons a l ih =>
        simp only [Multiset.filter_cons, Multiset.card_add, Multiset.count_cons, ih]
        split_ifs <;> simp_all only [Multiset.card_singleton, Multiset.card_zero, Fin.ext_iff] <;>
          omega
    simp only [List.sum_singleton, delta, List.getElem_ofFn, add, Nat.cast_add, Nat.cast_one]; ring

private def shift {n k} (a : Slot n) (c : Code n k) : Code n k :=
  ⟨⟨c.1.val.map (Equiv.subRight a).toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, by simp [(mem_powersetCard.mp c.1.property).2]⟩⟩, c.2.map (· - a)⟩

private lemma shift_zero {n k} (c : Code n k) : shift 0 c = c := by
  apply Prod.ext
  · apply Subtype.ext; ext i; simp [shift]
  · apply Subtype.ext; simp [shift]

private lemma shift_add {n k} (c : Code n k) (a b : Slot n) :
    shift b (shift a c) = shift (a + b) c := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [shift, map_map]; congr 1
    apply Function.Embedding.ext; intro i
    change i - a - b = i - (a + b); abel
  · change Sym.map _ (Sym.map _ c.2) = Sym.map _ c.2
    rw [Sym.map_map]; congr 1; funext i; change i - a - b = i - (a + b); abel

private lemma shifted {n k} (c : Code n k) (a : Slot n) :
    delta (shift a c) = (delta c).rotate a := by
  apply List.ext_getElem
  · simp [delta]
  · intro i hi hi'; have hi₀ : i < n + 1 := by simpa only [delta, List.length_ofFn] using hi
    rw [List.getElem_rotate]; simp only [delta, List.length_ofFn, List.getElem_ofFn]
    let j : Slot n := ⟨i, hi₀⟩
    have h : content (shift a c) = (content c).map (· - a) := by
      simp only [content, shift, Sym.coe_map, Multiset.map_add]; rfl
    change ((content (shift a c)).count j : ℤ) - 1 = ((content c).count (j + a) : ℤ) - 1
    rw [h, ← Multiset.count_map_eq_count' (· - a) _ (Equiv.subRight a).injective (j + a)]
    simp

private lemma unique_shift {n k} (c : Code n k) (hk : k ≤ n) : ∃! a : Slot n, Fit (shift a c) := by
  have hlen : (delta c).length = n + 1 := List.length_ofFn
  have sum := delta_take c (n + 1) le_rfl
  have take_all : (delta c).take (n + 1) = delta c := by
    simpa only [hlen] using List.take_length (l := delta c)
  rw [take_all] at sum
  have full : (content c).filter (fun x ↦ x.val < n + 1) = content c := Multiset.filter_eq_self.mpr
    (fun a _ ↦ a.isLt)
  rw [full, content_card c hk] at sum
  obtain ⟨r, hr, hu⟩ := raney_cycle_lemma_sum_neg_one_general (delta c) (by omega)
  have iff (a : Slot n) : Fit (shift a c) ↔
      ∀ t, t < (delta c).length → 0 ≤ (((delta c).rotate a.val).take t).sum := by
    rw [← shifted]; constructor
    · intro h t ht; rw [delta_take _ _ (by omega)]; have := h t (by omega); omega
    · intro h t ht; have H := h t (by omega); rw [delta_take _ _ (by omega)] at H; omega
  refine ⟨r.cast hlen, (iff _).mpr hr, fun a ha ↦ Fin.ext ?_⟩
  exact congrArg (fun z : Fin (delta c).length ↦ z.val) (hu (a.cast hlen.symm) ((iff a).mp ha))

private lemma circle_card (n k : ℕ) (hk : k ≤ n) :
    (n + 1) * Nat.card {c : Code n k // Fit c} = (n + 1).choose k * (2 * n - k).choose (n - k) := by
  classical
  let e : Slot n × {c : Code n k // Fit c} ≃ Code n k := Equiv.ofBijective
    (fun z ↦ shift z.1 z.2.val) ⟨by
      rintro ⟨a, ⟨c, hc⟩⟩ ⟨b, ⟨d, hd⟩⟩ he
      change shift a c = shift b d at he
      have ac : Fit (shift (-a) (shift a c)) := by simpa [shift_add, shift_zero] using hc
      have bd : Fit (shift (-b) (shift a c)) := by simpa [he, shift_add, shift_zero] using hd
      have ab := neg_inj.mp ((unique_shift (shift a c) hk).unique ac bd)
      subst b
      have cd := congrArg (shift (-a)) he
      simp only [shift_add, add_neg_cancel, shift_zero] at cd
      subst d; rfl, by
      intro d; obtain ⟨a, ha, _⟩ := unique_shift d hk
      exact ⟨⟨-a, ⟨shift a d, ha⟩⟩, by simp [shift_add, shift_zero]⟩⟩
  have h := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Slot n), Fintype.card_fin] at h
  rw [h, Nat.card_prod]; simp only [Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin, Sym.card_sym_eq_multichoose, Nat.multichoose_eq]
  congr 2; omega

-- Sorting the marked subset down and the multiset up recovers a unique cut word.
private def Shape {α : Type*} [LinearOrder α] (k : ℕ) (l : List α) :=
  (l.take k).Pairwise (· > ·) ∧ (l.drop k).Pairwise (· ≤ ·)

private def draw {n k} (c : Code n k) := c.1.val.sort (· ≥ ·) ++ (c.2 : Multiset _).sort (· ≤ ·)

private lemma draw_content {n k} (c : Code n k) : (draw c : Multiset _) = content c := by
  rw [draw, ← Multiset.coe_add, Finset.sort_eq, Multiset.sort_eq]; rfl

private lemma draw_shape {n k} (c : Code n k) : Shape k (draw c) := by
  have h : (c.1.val.sort (· ≥ ·)).length = k :=
    (Finset.length_sort _).trans (mem_powersetCard.mp c.1.property).2
  have pieces (l r : List (Slot n)) (hl : l.length = k) :
      (l ++ r).take k = l ∧ (l ++ r).drop k = r := by
    rw [← hl, List.take_left, List.drop_left]; trivial
  obtain ⟨hl, hr⟩ := pieces _ ((c.2 : Multiset (Slot n)).sort (· ≤ ·)) h
  rw [Shape, draw, hl, hr]
  exact ⟨c.1.val.sortedGT_sort.pairwise, Multiset.pairwise_sort _ _⟩

private def encode {n k} (l : List (Slot n)) (hn : l.length = n) (hk : k ≤ n) (h : Shape k l) :
    Code n k := ⟨⟨⟨((l.take k) : Multiset (Slot n)), h.1.nodup⟩,
    mem_powersetCard.mpr ⟨subset_univ _, by change (l.take k).length = k; simp [hn, hk]⟩⟩,
    ⟨((l.drop k) : Multiset (Slot n)), by simp [hn]⟩⟩

private lemma draw_encode {n k} (l : List (Slot n)) (hn hk h) :
    draw (encode (k := k) l hn hk h) = l := by
  change (((l.take k) : Multiset (Slot n)).sort (· ≥ ·)) ++
    (((l.drop k) : Multiset (Slot n)).sort (· ≤ ·)) = l
  rw [Multiset.coe_sort, Multiset.coe_sort, List.mergeSort_eq_self _ (h.1.imp (fun h ↦ le_of_lt h)),
    List.mergeSort_eq_self _ h.2, List.take_append_drop]

private lemma draw_inj {n k} : Function.Injective (draw (n := n) (k := k)) := by
  intro c d he
  have first (z : Code n k) : (z.1.val.sort (· ≥ ·)).length = k :=
    (Finset.length_sort _).trans (mem_powersetCard.mp z.1.property).2
  obtain ⟨h₁, h₂⟩ := List.append_inj he ((first c).trans (first d).symm)
  apply Prod.ext
  · apply Subtype.ext; apply Finset.val_inj.mp
    simpa only [Finset.sort_eq] using congrArg (fun l : List (Slot n) ↦ (l : Multiset (Slot n))) h₁
  · apply Sym.coe_injective
    simpa only [Multiset.sort_eq] using
      congrArg (fun l : List (Slot n) ↦ (l : Multiset (Slot n))) h₂

private def lifted {n} (f : Fin n → Fin n) := List.ofFn fun i ↦ (f i).castSucc

private lemma lower_count {n} (f : Fin n → Fin n) (t : ℕ) :
    ((lifted f : Multiset (Slot n)).filter (fun i ↦ i.val < t)).card =
      (univ.filter fun i ↦ (f i).val < t).card := by
  rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter, lifted,
    List.countP_ofFn]
  simp

private lemma fit_iff {n k} (c : Code n k) (f : Fin n → Fin n) (eq : draw c = lifted f) :
    Fit c ↔ IsParkingFunction n f := by
  rw [Fit, ← draw_content, eq, isParkingFunction_iff_card_filter_le]
  simp_rw [lower_count]
  constructor
  · intro h i; simpa only [Nat.lt_succ_iff, Fin.le_def] using h (i.val + 1) i.isLt
  · intro h t ht; cases t with
    | zero => omega
    | succ j => simpa only [Nat.lt_succ_iff, Fin.le_def] using h ⟨j, by omega⟩

private lemma codes_count (n k : ℕ) (hk : k ≤ n) :
    Nat.card {f : Fin n → Fin n // IsParkingFunction n f ∧ Shape k (lifted f)} =
      Nat.card {c : Code n k // Fit c} := by
  let enc (f : {f : Fin n → Fin n // IsParkingFunction n f ∧ Shape k (lifted f)}) :=
    encode (lifted f.val) List.length_ofFn hk f.property.2
  have ed (f) : draw (enc f) = lifted f.val := draw_encode ..
  apply Nat.card_congr
  apply Equiv.ofBijective (fun f ↦ ⟨enc f, (fit_iff _ _ (ed f)).mpr f.property.1⟩)
  constructor
  · intro f g h
    have e := congrArg (fun c : {c : Code n k // Fit c} ↦ draw c.val) h
    change draw (enc f) = draw (enc g) at e
    rw [ed, ed] at e
    have e' := List.ofFn_injective e
    exact Subtype.ext (funext fun i ↦ Fin.castSucc_injective _ (congrFun e' i))
  · rintro ⟨c, hc⟩
    have len : (draw c).length = n :=
      (congrArg Multiset.card (draw_content c)).trans (content_card c hk)
    have full : (content c).filter (fun i ↦ i.val < n) = content c :=
      Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) ((content_card c hk).symm ▸ hc n le_rfl)
    have small (i) (hi : i < (draw c).length) : ((draw c)[i]).val < n :=
      Multiset.filter_eq_self.mp full _ ((draw_content c) ▸
        (show (draw c)[i] ∈ draw c from List.getElem_mem hi))
    let f (i : Fin n) : Fin n := ⟨((draw c)[i.val]'(len.symm ▸ i.isLt)).val, small _ _⟩
    have e : draw c = lifted f := by
      apply List.ext_getElem; · simpa [lifted] using len
      intro i hi hi'; simp only [lifted, List.getElem_ofFn]; rfl
    let z : {f : Fin n → Fin n // IsParkingFunction n f ∧ Shape k (lifted f)} :=
      ⟨f, (fit_iff _ _ e).mp hc, e ▸ draw_shape c⟩
    exact ⟨z, Subtype.ext (draw_inj ((ed z).trans e.symm))⟩

private def desc {n} (f : Fin n → Fin n) : Finset ℕ :=
  (univ.filter (fun i ↦ ∃ j, j.val = i.val + 1 ∧ f j < f i)).image (fun i ↦ i.val + 1)

private lemma mem_desc {n} (f : Fin n → Fin n) (u : ℕ) : u ∈ desc f ↔
    ∃ (i : ℕ) (hi : i + 1 < n), u = i + 1 ∧ f ⟨i + 1, hi⟩ < f ⟨i, by omega⟩ := by
  constructor
  · intro h; obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨j, hj, h⟩ := (mem_filter.mp hi).2
    exact ⟨i.val, hj ▸ j.isLt, rfl, by simpa only [← hj] using h⟩
  · rintro ⟨i, hi, rfl, h⟩
    exact mem_image.mpr ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, ⟨⟨_, hi⟩, rfl, h⟩⟩, rfl⟩

private lemma shape_iff {n k} (hk : k ≤ n) (f : Fin n → Fin n) :
    Shape k (lifted f) ↔ Icc 1 (k - 1) ⊆ desc f ∧ desc f ⊆ Icc 1 k := by
  have adj (i : ℕ) (hi : i + 1 < n) : i + 1 ∈ desc f ↔ f ⟨i + 1, hi⟩ < f ⟨i, by omega⟩ := by
    rw [mem_desc]; constructor
    · rintro ⟨j, hj, he, h⟩
      obtain rfl : i = j := by omega
      exact h
    · exact fun h ↦ ⟨i, hi, rfl, h⟩
  simp only [Shape, ← List.isChain_iff_pairwise, List.isChain_iff_getElem, List.getElem_take,
    List.getElem_drop, lifted, List.length_take, List.length_drop, List.length_ofFn,
    List.getElem_ofFn, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_le_castSucc_iff,
    Nat.min_eq_left hk]
  constructor
  · rintro ⟨hl, hr⟩; constructor
    · intro t ht; obtain ⟨ha, hb⟩ := mem_Icc.mp ht
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      exact (adj i (by omega)).mpr (hl i (by omega))
    · intro t ht; obtain ⟨i, hi, rfl, hd⟩ := (mem_desc f _).mp ht
      apply mem_Icc.mpr; refine ⟨by omega, ?_⟩; by_contra! h
      have hh := hr (i - k) (by omega); simp only [Nat.add_sub_of_le (by omega : k ≤ i),
        ← Nat.add_assoc] at hh
      exact hd.not_ge hh
  · rintro ⟨hl, hr⟩; constructor
    · intro i hi; exact (adj i (by omega)).mp (hl (mem_Icc.mpr ⟨by omega, by omega⟩))
    · intro i hi; apply le_of_not_gt; intro h
      have d := (adj (k + i) (by omega)).mpr h
      have := (mem_Icc.mp (hr d)).2; omega

private def exactWords (n k : ℕ) := (univ.filter (IsParkingFunction n)).filter
  (fun f ↦ desc f = Icc 1 k)

private lemma fit_card (n k : ℕ) (hk : k ≤ n) :
    (n + 1) * ((univ.filter (IsParkingFunction n)).filter
      (fun f ↦ Icc 1 (k - 1) ⊆ desc f ∧ desc f ⊆ Icc 1 k)).card =
      (n + 1).choose k * (2 * n - k).choose (n - k) := by
  classical
  have eq := (Nat.card_congr (Equiv.subtypeEquivRight (fun f : Fin n → Fin n ↦
    and_congr_right' (shape_iff hk f).symm))).trans (codes_count n k hk)
  have h := circle_card n k hk
  rw [← eq, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  simpa only [filter_filter] using h

private lemma base_count (n : ℕ) : (n + 1) * (exactWords n 0).card = (2 * n).choose n := by
  have h := fit_card n 0 (Nat.zero_le _)
  simpa [exactWords] using h

private lemma step_count (n k : ℕ) (hk : k + 1 ≤ n) :
    (n + 1) * ((exactWords n k).card + (exactWords n (k + 1)).card) =
      (n + 1).choose (k + 1) * (2 * n - (k + 1)).choose (n - (k + 1)) := by
  have sets : ((univ.filter (IsParkingFunction n)).filter
      (fun f ↦ Icc 1 k ⊆ desc f ∧ desc f ⊆ Icc 1 (k + 1))) =
      exactWords n k ∪ exactWords n (k + 1) := by
    ext f; simp only [exactWords, mem_union, mem_filter, mem_univ, true_and, ← and_or_left]
    apply and_congr_right'; constructor
    · rintro ⟨h₁, h₂⟩
      have cover := wcovBy_insert (Icc 1 k) (k + 1)
      rw [insert_Icc_right_eq_Icc_add_one (by omega)] at cover
      exact cover.eq_or_eq h₁ h₂
    · rintro (h | h) <;> rw [h] <;>
        exact ⟨by simp [Icc_subset_Icc_right], by simp [Icc_subset_Icc_right]⟩
  have dis : Disjoint (exactWords n k) (exactWords n (k + 1)) := by
    apply disjoint_left.mpr; intro f h₁ h₂
    have h := (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    have : k + 1 ∈ Icc 1 k := h ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩
    exact (Nat.not_succ_le_self _) (mem_Icc.mp this).2
  have h := fit_card n (k + 1) hk
  rwa [Nat.add_one_sub_one, sets, card_union_of_disjoint dis] at h

private abbrev choose (n k : ℕ) : ℚ := n.choose k
private abbrev answer (n k : ℕ) : ℚ := 1 / n * choose n k * choose (2 * n - k) (n - k - 1)

-- Adjacent binomial ratios verify the boundary recurrence without natural division.
private lemma closed (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    ((exactWords n k).card : ℚ) = answer n k := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have den : (n : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  induction k with
  | zero =>
    have hc : ((n : ℚ) + 1) * (exactWords n 0).card = choose (2 * n) n := by
      exact_mod_cast base_count n
    have h := Nat.choose_succ_right_eq (2 * n) (n - 1)
    rw [Nat.sub_add_cancel hn, show 2 * n - (n - 1) = n + 1 by omega] at h
    have h' : choose (2 * n) n * n = choose (2 * n) (n - 1) * ((n : ℚ) + 1) := by exact_mod_cast h
    simp only [answer, choose, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    field_simp
    rw [← hc] at h'
    apply mul_right_cancel₀ den
    linear_combination h'
  | succ k ih =>
    have hrec : ((n : ℚ) + 1) * ((exactWords n k).card + ((exactWords n (k + 1)).card : ℚ)) =
        choose (n + 1) (k + 1) * choose (2 * n - (k + 1)) (n - (k + 1)) := by
      exact_mod_cast step_count n k (by omega)
    rw [ih (by omega)] at hrec
    let A := choose (n + 1) (k + 1)
    let T := 2 * n - (k + 1)
    let m := n - (k + 1)
    let B := choose T m
    have h₁ : choose n k = ((k : ℚ) + 1) * A / (n + 1) := by
      apply (eq_div_iff den).mpr
      have h := Nat.add_one_mul_choose_eq n k
      rw [mul_comm, mul_comm ((k : ℚ) + 1)]
      dsimp only [A]; exact_mod_cast h
    have h₂ : choose n (k + 1) = ((n : ℚ) - k) * A / (n + 1) := by
      apply (eq_div_iff den).mpr
      have h := Nat.choose_mul_succ_eq n (k + 1)
      rw [show n + 1 - (k + 1) = n - k by omega] at h
      rw [← Nat.cast_sub (by omega : k ≤ n), mul_comm (↑(n - k) : ℚ)]
      dsimp only [A]; exact_mod_cast h
    have h₃ : choose (2 * n - k) (n - k - 1) = (2 * (n : ℚ) - k) * B / (n + 1) := by
      apply (eq_div_iff den).mpr
      have h := Nat.choose_mul_succ_eq T m
      rw [show T + 1 - m = n + 1 by dsimp [T, m]; omega,
        show T + 1 = 2 * n - k by dsimp [T]; omega] at h
      have cast : 2 * (n : ℚ) - k = ((2 * n - k : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [cast, show n - k - 1 = m by dsimp [m]; omega, mul_comm (↑(2 * n - k) : ℚ)]
      dsimp only [B]; exact_mod_cast h.symm
    have h₄ : choose T (m - 1) = ((n : ℚ) - k - 1) * B / (n + 1) := by
      apply (eq_div_iff den).mpr
      have h := Nat.choose_succ_right_eq T (m - 1)
      rw [show m - 1 + 1 = m by dsimp [m]; omega,
        show T - (m - 1) = n + 1 by dsimp [m, T]; omega] at h
      have cast : ((m : ℕ) : ℚ) = (n : ℚ) - k - 1 := by
        dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← cast, mul_comm (m : ℚ)]
      dsimp only [B]; exact_mod_cast h.symm
    change ((n : ℚ) + 1) * (1 / n * choose n k * choose (2 * n - k) (n - k - 1) + _) = A * B at hrec
    change _ = 1 / n * choose n (k + 1) * choose T (m - 1)
    rw [h₁, h₃] at hrec
    rw [h₂, h₄]
    field_simp [hn', den] at hrec ⊢
    linear_combination hrec

end MetaMathlibExt.InitialDescents

namespace MetaMathlibExt

local notation "pfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f) Finset.univ
local notation "desSet" w:max =>
  Finset.image (fun i => Fin.val i + 1)
    (Finset.filter (fun i => ∃ j, Fin.val j = Fin.val i + 1 ∧ w j < w i) Finset.univ)

/-- **Parking functions with descent set $\{1, \dots, k\}$.** Let $n \ge 1$ and
$0 \le k \le n - 1$. The number of parking functions $(a_1, \dots, a_n)$ of length $n$ whose descent
set $\{i : 1 \le i \le n - 1,\ a_i > a_{i+1}\}$ is exactly $\{1, \dots, k\}$ (empty when $k = 0$)
equals $\frac{1}{n}\binom{n}{k}\binom{2n-k}{n-k-1}$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Proposition 24
(`jis-2024-24.8.6-prop-24`). -/
public theorem parkingFunction_descentSet_initial_card (n k : ℕ) (hn : 1 ≤ n)
    (hk : k ≤ n - 1) :
    ((((pfSet n).filter (fun f => desSet f = Finset.Icc 1 k)).card : ℕ) : ℚ) =
      1 / n * (n.choose k : ℚ) * ((2 * n - k).choose (n - k - 1) : ℚ) :=
  InitialDescents.closed n hn k (by omega)

end MetaMathlibExt
