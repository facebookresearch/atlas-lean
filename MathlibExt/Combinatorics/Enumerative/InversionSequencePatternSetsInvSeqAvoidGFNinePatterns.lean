/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Inversion sequences avoiding nine length-3 patterns

Let `B = {000, 010, 100, 101, 102, 110, 120, 201, 210}`. An inversion sequence `e` avoids `B`
exactly when `e_i < e_k` and `e_i ≤ e_j` for all `i < j < k`: its entries before the last one
increase weakly, and `e_i < e_{i+2}` for every `i`. Call an inversion sequence *valid* when all
its entries satisfy these conditions, the last one included. Splitting a valid sequence at its
last position `p` with `e_p = p` gives the Motzkin recurrence for the numbers `M_n` of valid
sequences of length `n`, so `M = 1 + x M + x² M²`. Counting avoiders and valid sequences by
their last two entries gives `|I_{n+1}(B)| + |I_n(B)| = 2 M_{n+1} - M_n` for `n ≥ 1`, that is
`(1 + x) F_B = (2 - x) M - 2`. Since `1 - x - 2x² M` is the square root of `1 - 2x - 3x²` with
constant term `1`, the closed form follows.

Sequences are stored as lists with the newest entry first.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24 (2024),
  Article A76, Theorem 22 (pp. 106–107).
-/

namespace MetaMathlibExt

open Finset PowerSeries

namespace invSeqAvoidGF_nine_patterns

/-! ### Valid prefixes, stored newest entry first -/

/-- The least admissible next entry after the reversed list `r`. -/
private def lo : List ℕ → ℕ
  | [] => 0
  | [b] => b
  | b :: c :: _ => if c = b then b + 1 else b

/-- Reversed weakly increasing inversion sequences in which no value occurs three times. -/
private def ValidR : List ℕ → Prop
  | [] => True
  | a :: r => ValidR r ∧ lo r ≤ a ∧ a ≤ r.length

/-- The reversed valid sequences of length `L`, built by adding admissible newest entries. -/
private def V : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (V L).biUnion fun r => (Ico (lo r) (L + 1)).image (· :: r)

private theorem mem_V {L : ℕ} {r : List ℕ} : r ∈ V L ↔ r.length = L ∧ ValidR r := by
  induction L generalizing r with
  | zero => cases r <;> simp [V, ValidR]
  | succ L ih =>
    cases r with
    | nil => simp [V]
    | cons a r =>
      simp only [V, mem_biUnion, mem_image, mem_Ico, List.cons.injEq, ih, List.length_cons,
        ValidR]
      constructor
      · rintro ⟨r', ⟨hl, hv⟩, x, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨by omega, hv, h1, by omega⟩
      · rintro ⟨hl, hv, h1, h2⟩
        exact ⟨r, ⟨by omega, hv⟩, a, ⟨h1, by omega⟩, rfl, rfl⟩

private theorem lt_length_of_mem {r : List ℕ} (h : ValidR r) : ∀ x ∈ r, x < r.length := by
  induction r with
  | nil => simp
  | cons a r ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa using Nat.lt_succ_of_le h.2.2
    · simpa using Nat.lt_succ_of_lt (ih h.1 x hx)

private theorem lo_le {r : List ℕ} (h : ValidR r) : lo r ≤ r.length := by
  match r, h with
  | [], _ => simp [lo]
  | [b], h => simpa [lo] using Nat.le_succ_of_le h.2.2
  | b :: c :: t, h =>
    simp only [lo, List.length_cons]
    have := h.2.2
    simp only [List.length_cons] at this
    split_ifs <;> omega

/-! ### The Motzkin recurrence for valid prefixes -/

/-- The last position `p` of a reversed sequence whose entry is `p`. -/
private def lastTight : List ℕ → ℕ
  | [] => 0
  | a :: r => if a = r.length then r.length else lastTight r

/-- The reversed valid sequence whose last position `p` with entry `p` is followed by `p`, with
the shorter valid sequences `t` before and `s` (shifted by `p + 1`) after. -/
private def glue (p : ℕ) (s t : List ℕ) : List ℕ := s.map (· + (p + 1)) ++ p :: p :: t

private theorem lo_glue (p : ℕ) (s t : List ℕ) : lo (glue p s t) = lo s + (p + 1) := by
  match s with
  | [] => simp [glue, lo]
  | [b] => simp [glue, lo]; omega
  | b :: c :: s => simp [glue, lo]; split_ifs <;> omega

private theorem glue_cons (p a : ℕ) (s t : List ℕ) :
    glue p (a :: s) t = (a + (p + 1)) :: glue p s t := rfl

private theorem length_glue (p : ℕ) (s t : List ℕ) :
    (glue p s t).length = s.length + t.length + 2 := by
  simp [glue]; omega

private theorem validR_pp {p : ℕ} {t : List ℕ} (ht : t ∈ V p) : ValidR (p :: p :: t) := by
  obtain ⟨hl, hv⟩ := mem_V.mp ht
  have hlo := lo_le hv
  have hlt := lt_length_of_mem hv
  refine ⟨⟨hv, by omega, by omega⟩, ?_, by simp; omega⟩
  match t, hlt with
  | [], _ => simp [lo]
  | c :: t, hlt =>
    have := hlt c (by simp)
    simp only [lo]
    split_ifs <;> omega

private theorem validR_glue {p : ℕ} {s t : List ℕ} (hs : ValidR s) (ht : t ∈ V p) :
    ValidR (glue p s t) := by
  induction s with
  | nil => exact validR_pp ht
  | cons a s ih =>
    have hl := (mem_V.mp ht).1
    rw [glue_cons]
    refine ⟨ih hs.1, ?_, ?_⟩
    · rw [lo_glue]; have := hs.2.1; omega
    · rw [length_glue]; have := hs.2.2; omega

private theorem lastTight_glue {p : ℕ} {s t : List ℕ} (hs : ValidR s) (ht : t.length = p) :
    lastTight (glue p s t) = p := by
  induction s with
  | nil => simp [glue, lastTight, ht]
  | cons a s ih =>
    have h1 := hs.2.2
    have h2 : (glue p s t).length = s.length + p + 2 := by rw [length_glue, ht]
    change (if a + (p + 1) = (glue p s t).length then _ else lastTight (glue p s t)) = p
    split_ifs with h
    · omega
    · exact ih hs.1

private theorem glue_inj {p p' : ℕ} {s s' t t' : List ℕ} (hs : ValidR s) (hs' : ValidR s')
    (ht : t.length = p) (ht' : t'.length = p') (h : glue p s t = glue p' s' t') :
    p = p' ∧ s = s' ∧ t = t' := by
  have hp : p = p' := by rw [← lastTight_glue hs ht, ← lastTight_glue hs' ht', h]
  subst hp
  have hl : s.length = s'.length := by
    have := congrArg List.length h
    rw [length_glue, length_glue] at this
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h (by simpa using hl)
  refine ⟨rfl, List.map_injective_iff.mpr (add_left_injective _) h1, ?_⟩
  simpa using h2

private theorem decompose (m : ℕ) {r : List ℕ} (hr : r ∈ V (m + 2)) :
    (∃ q ∈ V (m + 1), r = (m + 1) :: q) ∨
      ∃ p ≤ m, ∃ s ∈ V (m - p), ∃ t ∈ V p, r = glue p s t := by
  induction m generalizing r with
  | zero =>
    obtain ⟨hl, hv⟩ := mem_V.mp hr
    match r, hl, hv with
    | [a, b], _, hv =>
      obtain ⟨⟨-, -, hb⟩, ha, ha'⟩ := hv
      simp only [List.length_cons, List.length_nil, lo] at hb ha ha'
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · right
        refine ⟨0, le_rfl, [], by simp [V], [], by simp [V], ?_⟩
        simp [glue]; omega
      · left
        exact ⟨[b], mem_V.mpr ⟨rfl, ⟨trivial, by simp [lo], by simpa using hb⟩⟩, rfl⟩
  | succ m ih =>
    obtain ⟨hl, hv⟩ := mem_V.mp hr
    match r, hl, hv with
    | a :: r0, hl, ⟨hv0, hlo, ha⟩ =>
      simp only [List.length_cons] at hl ha
      have hr0 : r0 ∈ V (m + 2) := mem_V.mpr ⟨by omega, hv0⟩
      by_cases hat : a = m + 2
      · left; exact ⟨r0, hr0, by rw [hat]⟩
      right
      rcases ih hr0 with ⟨q, hq, rfl⟩ | ⟨p, hp, s, hs, t, ht, rfl⟩
      · obtain ⟨hql, hqv⟩ := mem_V.mp hq
        have hlo' : lo ((m + 1) :: q) = m + 1 := by
          cases q with
          | nil => simp at hql
          | cons c q' =>
            have := hqv.2.2
            simp only [List.length_cons] at hql this
            simp only [lo]; split_ifs <;> omega
        rw [hlo'] at hlo
        refine ⟨m + 1, le_rfl, [], by simp [V], q, hq, ?_⟩
        simp [glue]; omega
      · have hs' := mem_V.mp hs
        have ht' := mem_V.mp ht
        rw [lo_glue] at hlo
        rw [length_glue] at hl ha
        refine ⟨p, by omega, (a - (p + 1)) :: s, ?_, t, ht, ?_⟩
        · refine mem_V.mpr ⟨by simp; omega, hs'.2, by omega, by omega⟩
        · simp [glue]; omega

private theorem card_V_succ_succ (m : ℕ) :
    (V (m + 2)).card = (V (m + 1)).card +
      ∑ p ∈ range (m + 1), (V p).card * (V (m - p)).card := by
  have hset : V (m + 2) = (V (m + 1)).image ((m + 1) :: ·) ∪
      (range (m + 1)).biUnion fun p =>
        (V (m - p) ×ˢ V p).image fun st => glue p st.1 st.2 := by
    ext r
    constructor
    · intro hr
      rcases decompose m hr with ⟨q, hq, rfl⟩ | ⟨p, hp, s, hs, t, ht, rfl⟩
      · exact mem_union_left _ (mem_image_of_mem _ hq)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨p, by simp; omega, ?_⟩)
        exact mem_image.mpr ⟨(s, t), mem_product.mpr ⟨hs, ht⟩, rfl⟩
    · intro hr
      rcases mem_union.mp hr with hr | hr
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
        obtain ⟨hl, hv⟩ := mem_V.mp hq
        exact mem_V.mpr ⟨by simp [hl], hv, by
          have := lo_le hv; omega, by omega⟩
      · obtain ⟨p, hp, hr⟩ := mem_biUnion.mp hr
        obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp hr
        obtain ⟨hs, ht⟩ := mem_product.mp hst
        simp only [mem_range] at hp
        have hs' := mem_V.mp hs
        have ht' := mem_V.mp ht
        refine mem_V.mpr ⟨?_, validR_glue hs'.2 ht⟩
        rw [length_glue, hs'.1, ht'.1]; omega
  rw [hset, card_union_of_disjoint, card_image_of_injective _ (fun _ _ h => List.cons_injective h),
    card_biUnion]
  · congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [card_image_of_injOn, card_product, mul_comm]
    rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hst hst'
    obtain ⟨-, rfl, rfl⟩ := glue_inj (mem_V.mp hst.1).2 (mem_V.mp hst'.1).2
      (mem_V.mp hst.2).1 (mem_V.mp hst'.2).1 h
    rfl
  · intro p _ p' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro r hr hr'
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp hr
    obtain ⟨⟨s', t'⟩, hst', h⟩ := mem_image.mp hr'
    obtain ⟨hs, ht⟩ := mem_product.mp hst
    obtain ⟨hs', ht'⟩ := mem_product.mp hst'
    exact hne (glue_inj (mem_V.mp hs').2 (mem_V.mp hs).2 (mem_V.mp ht').1 (mem_V.mp ht).1 h).1.symm
  · rw [disjoint_left]
    intro r hr hr'
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    obtain ⟨p, hp, hr'⟩ := mem_biUnion.mp hr'
    obtain ⟨⟨s, t⟩, hst, h⟩ := mem_image.mp hr'
    obtain ⟨hs, ht⟩ := mem_product.mp hst
    simp only [mem_range] at hp
    have h1 := lastTight_glue (mem_V.mp hs).2 (mem_V.mp ht).1
    rw [h] at h1
    have h2 : lastTight ((m + 1) :: q) = m + 1 := by
      simp [lastTight, (mem_V.mp hq).1]
    omega


/-! ### Counting by the last entry -/

/-- The least admissible last entry of an avoider whose other entries form `r`. -/
private def lo' : List ℕ → ℕ
  | _ :: c :: _ => c + 1
  | _ => 0

/-- The reversed avoiders of length `L`. -/
private def W : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (V L).biUnion fun r => (Ico (lo' r) (L + 1)).image (· :: r)

private theorem pairwiseDisjoint_cons (L : ℕ) (f : List ℕ → ℕ) :
    (V L : Set (List ℕ)).PairwiseDisjoint fun r => (Ico (f r) (L + 1)).image (· :: r) := by
  intro r _ r' _ hne
  simp only [Function.onFun]
  rw [disjoint_left]
  intro l hl hl'
  obtain ⟨x, -, rfl⟩ := mem_image.mp hl
  obtain ⟨x', -, h⟩ := mem_image.mp hl'
  exact hne (List.cons.inj h).2.symm

private theorem sum_cons (L : ℕ) (f : List ℕ → ℕ) (φ : List ℕ → ℤ) :
    ∑ l ∈ (V L).biUnion (fun r => (Ico (f r) (L + 1)).image (· :: r)), φ l =
      ∑ r ∈ V L, ∑ x ∈ Ico (f r) (L + 1), φ (x :: r) := by
  rw [sum_biUnion (pairwiseDisjoint_cons L f)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_image fun _ _ _ _ h => (List.cons.inj h).1]

private theorem card_cons (L : ℕ) (f : List ℕ → ℕ) (hf : ∀ r ∈ V L, f r ≤ L + 1) :
    (((V L).biUnion (fun r => (Ico (f r) (L + 1)).image (· :: r))).card : ℤ) =
      ∑ r ∈ V L, ((L : ℤ) + 1 - f r) := by
  rw [card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  rw [sum_cons L f (fun _ => 1)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (hf r hr)]
  push_cast; ring

private theorem card_V_succ (L : ℕ) :
    ((V (L + 1)).card : ℤ) = ∑ r ∈ V L, ((L : ℤ) + 1 - lo r) :=
  card_cons L lo fun r hr => by
    have := lo_le (mem_V.mp hr).2; rw [(mem_V.mp hr).1] at this; omega

private theorem lo'_le {r : List ℕ} (h : ValidR r) : lo' r ≤ r.length := by
  match r, h with
  | [], _ => simp [lo']
  | [_], _ => simp [lo']
  | b :: c :: t, h =>
    have := lt_length_of_mem h.1 c (by simp)
    simp only [lo', List.length_cons] at this ⊢
    omega

private theorem card_W_succ (L : ℕ) :
    ((W (L + 1)).card : ℤ) = ∑ r ∈ V L, ((L : ℤ) + 1 - lo' r) :=
  by
    rw [W]
    exact card_cons L lo' fun r hr => by
      have := lo'_le (mem_V.mp hr).2; rw [(mem_V.mp hr).1] at this; omega

private theorem two_sum_Ico (c t : ℕ) :
    ∑ y ∈ Ico (c + 1) (c + 1 + t), (2 * (y : ℤ)) = t * (2 * c + t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
    push_cast; ring

/-- The sum over the children of a reversed prefix ending in `c`, with `L = c + 2 + t`. -/
private theorem sum_children_inner (c t l : ℕ) (hl : l = c ∨ l = c + 1) :
    ∑ y ∈ Ico l (c + 1 + t),
      (-(if c = y then 1 else 2) * ((c : ℤ) + 1 + t - y) + ((c : ℤ) + 1 + t - c)) = 0 := by
  have hmain : ∑ y ∈ Ico (c + 1) (c + 1 + t),
      (-(if c = y then 1 else 2) * ((c : ℤ) + 1 + t - y) + ((c : ℤ) + 1 + t - c)) = 0 := by
    have : ∀ y ∈ Ico (c + 1) (c + 1 + t),
        (-(if c = y then 1 else 2) * ((c : ℤ) + 1 + t - y) + ((c : ℤ) + 1 + t - c)) =
          2 * (y : ℤ) - (2 * c + t + 1) := by
      intro y hy
      rw [ite_eq_right (by simp at hy; omega)]
      ring
    rw [sum_congr rfl this, sum_sub_distrib, two_sum_Ico, sum_const, Nat.card_Ico]
    simp only [nsmul_eq_mul]
    push_cast [show c + 1 + t - (c + 1) = t by omega]
    ring
  rcases hl with rfl | rfl
  · rw [sum_eq_sum_Ico_succ_bot (by omega), hmain]
    simp
  · exact hmain

/-- The sum over the children of a reversed prefix ending in `a`, with `L = a + 2 + t`. -/
private theorem sum_children_outer (a t l : ℕ) (hl : l = a ∨ l = a + 1) :
    ∑ x ∈ Ico l (a + 2 + t),
      (2 * ((if a = x then x + 1 else x : ℕ) : ℤ) - (a + 1) - (a + 2 + t)) =
        -(if l = a then 2 else 1) * ((t : ℤ) + 1) := by
  have hmain : ∑ x ∈ Ico (a + 1) (a + 1 + (t + 1)),
      (2 * ((if a = x then x + 1 else x : ℕ) : ℤ) - (a + 1) - (a + 2 + t)) = -((t : ℤ) + 1) := by
    have : ∀ x ∈ Ico (a + 1) (a + 1 + (t + 1)),
        (2 * ((if a = x then x + 1 else x : ℕ) : ℤ) - (a + 1) - (a + 2 + t)) =
          2 * (x : ℤ) - (2 * a + t + 3) := by
      intro x hx
      rw [ite_eq_right (by simp at hx; omega)]
      ring
    rw [sum_congr rfl this, sum_sub_distrib, two_sum_Ico, sum_const, Nat.card_Ico]
    simp only [nsmul_eq_mul]
    push_cast [show a + 1 + (t + 1) - (a + 1) = t + 1 by omega]
    ring
  rw [show a + 2 + t = a + 1 + (t + 1) by omega]
  rcases hl with rfl | rfl
  · rw [sum_eq_sum_Ico_succ_bot (by omega), hmain, ite_eq_left rfl, ite_eq_left rfl]
    push_cast; ring
  · rw [hmain, ite_eq_right (by omega)]
    ring

private theorem lo_cons_eq {a : ℕ} {r : List ℕ} : lo (a :: r) = a ∨ lo (a :: r) = a + 1 := by
  cases r with
  | nil => simp [lo]
  | cons c r => simp only [lo]; split_ifs <;> simp

private theorem key (m : ℕ) :
    ((W (m + 4)).card : ℤ) + (W (m + 3)).card = 2 * (V (m + 4)).card - (V (m + 3)).card := by
  set L := m + 3 with hL
  have h1 : ((W (L + 1)).card : ℤ) - 2 * (V (L + 1)).card + (V L).card =
      ∑ h ∈ V L, (2 * (lo h : ℤ) - lo' h - L) := by
    rw [card_W_succ, card_V_succ, card_eq_sum_ones (V L), Nat.cast_sum, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    push_cast; ring
  have h2 : ∑ h ∈ V L, (2 * (lo h : ℤ) - lo' h - L) =
      ∑ k ∈ V (m + 2), -(if lo k = k.headD 0 then 2 else 1) * ((L : ℤ) - 1 - k.headD 0) := by
    rw [show V L = (V (m + 2)).biUnion fun r => (Ico (lo r) (m + 2 + 1)).image (· :: r) from rfl,
      sum_cons]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hkl, hkv⟩ := mem_V.mp hk
    match k, hkl, hkv with
    | a :: k0, hkl, hkv =>
      have ha := hkv.2.2
      simp only [List.length_cons] at hkl ha
      have := sum_children_outer a (m + 1 - a) (lo (a :: k0)) lo_cons_eq
      rw [show a + 2 + (m + 1 - a) = m + 2 + 1 by omega] at this
      simp only [List.headD_cons]
      convert this using 2 with x
      · simp only [lo, lo', hL]
        split_ifs <;> push_cast <;> omega
      · by_cases h : lo (a :: k0) = a <;> simp [h]
      · rw [hL]; push_cast; omega
  have h3 : ((W L).card : ℤ) = ∑ k ∈ V (m + 2), ((L : ℤ) - lo' k) := by
    rw [hL, card_W_succ]
    push_cast; rfl
  have h4 : ∑ k ∈ V (m + 2),
      (-(if lo k = k.headD 0 then 2 else 1) * ((L : ℤ) - 1 - k.headD 0) + ((L : ℤ) - lo' k)) =
        0 := by
    rw [show V (m + 2) = (V (m + 1)).biUnion fun r => (Ico (lo r) (m + 1 + 1)).image (· :: r)
      from rfl, sum_cons]
    refine sum_eq_zero fun g hg => ?_
    obtain ⟨hgl, hgv⟩ := mem_V.mp hg
    match g, hgl, hgv with
    | c :: g0, hgl, hgv =>
      have hc := hgv.2.2
      simp only [List.length_cons] at hgl hc
      have := sum_children_inner c (m + 1 - c) (lo (c :: g0)) lo_cons_eq
      rw [show c + 1 + (m + 1 - c) = m + 1 + 1 by omega] at this
      rw [← this]
      refine sum_congr rfl fun y _ => ?_
      simp only [List.headD_cons, lo, lo', hL]
      push_cast [show ((m + 1 - c : ℕ) : ℤ) = m + 1 - c by omega]
      by_cases hcy : c = y
      · subst hcy; simp; ring
      · simp [hcy]; ring
  rw [sum_add_distrib] at h4
  rw [show m + 4 = L + 1 from rfl]
  linarith

/-! ### From pattern avoidance to valid prefixes -/

private theorem validR_iff {r : List ℕ} : ValidR r ↔
    (∀ j (h : j < r.length), r[j] + j + 1 ≤ r.length) ∧
      (∀ j (h : j + 1 < r.length), r[j + 1] ≤ r[j]) ∧
      (∀ j (h : j + 2 < r.length), r[j + 2] < r[j]) := by
  induction r with
  | nil => simp [ValidR]
  | cons a r ih =>
    simp only [ValidR, ih, List.length_cons]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hlo, ha⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · cases j with
        | zero => simp; omega
        | succ j => simp only [List.getElem_cons_succ]; have := h1 j (by omega); omega
      · cases j with
        | zero =>
          match r, hlo with
          | [b], hlo => simpa [lo] using hlo
          | b :: c :: r, hlo => simp only [lo] at hlo; simp; split_ifs at hlo <;> omega
        | succ j => simpa using h2 j (by omega)
      · cases j with
        | zero =>
          match r, hlo, h2 with
          | b :: c :: r, hlo, h2 =>
            have := h2 0 (by simp)
            simp only [lo] at hlo; simp at this ⊢; split_ifs at hlo <;> omega
        | succ j => simpa using h3 j (by omega)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_, by simpa using h1 0 (by omega)⟩
      · have := h1 (j + 1) (by omega)
        simp only [List.getElem_cons_succ] at this; omega
      · have := h2 (j + 1) (by omega)
        simpa only [List.getElem_cons_succ] using this
      · have := h3 (j + 1) (by omega)
        simpa only [List.getElem_cons_succ] using this
      match r, h2, h3 with
      | [], _, _ => simp [lo]
      | [b], h2, _ => simpa [lo] using h2 0 (by simp)
      | b :: c :: r, h2, h3 =>
        have e1 := h2 0 (by simp)
        have e2 := h3 0 (by simp)
        simp at e1 e2
        simp only [lo]; split_ifs <;> omega

private theorem mem_W_succ {L : ℕ} {r : List ℕ} : r ∈ W (L + 1) ↔
    ∃ x r0, r = x :: r0 ∧ r0 ∈ V L ∧ lo' r0 ≤ x ∧ x ≤ L := by
  simp only [W, mem_biUnion, mem_image, mem_Ico]
  constructor
  · rintro ⟨r0, hr0, x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, r0, rfl, hr0, h1, by omega⟩
  · rintro ⟨x, r0, rfl, hr0, h1, h2⟩
    exact ⟨r0, hr0, x, ⟨h1, by omega⟩, rfl⟩

/-- The nine patterns. -/
private abbrev B : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
    ![2, 0, 1], ![2, 1, 0]}

private theorem triple_iff (x y z : ℕ) :
    (∀ p ∈ B, ¬ InvSeqPatternSameOrder x y z p) ↔ x < z ∧ x ≤ y := by
  have h000 : InvSeqPatternSameOrder x y z ![0, 0, 0] ↔ x = y ∧ y = z := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h010 : InvSeqPatternSameOrder x y z ![0, 1, 0] ↔ x = z ∧ x < y := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h100 : InvSeqPatternSameOrder x y z ![1, 0, 0] ↔ y = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h101 : InvSeqPatternSameOrder x y z ![1, 0, 1] ↔ x = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h102 : InvSeqPatternSameOrder x y z ![1, 0, 2] ↔ y < x ∧ x < z := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h110 : InvSeqPatternSameOrder x y z ![1, 1, 0] ↔ x = y ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h120 : InvSeqPatternSameOrder x y z ![1, 2, 0] ↔ x < y ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h201 : InvSeqPatternSameOrder x y z ![2, 0, 1] ↔ y < z ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h210 : InvSeqPatternSameOrder x y z ![2, 1, 0] ↔ z < y ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton, h000, h010, h100, h101, h102, h110,
    h120, h201, h210]
  omega

private theorem avoid_iff {n : ℕ} (e : Fin n → ℕ) :
    (∀ p ∈ B, ¬ InvSeqContainsPattern e p) ↔
      ∀ i j k : Fin n, i < j → j < k → e i < e k ∧ e i ≤ e j := by
  simp only [invSeqContainsPattern_iff_exists_indices]
  constructor
  · intro h i j k hij hjk
    exact (triple_iff _ _ _).mp fun p hp hs => h p hp ⟨i, j, k, hij, hjk, hs⟩
  · rintro h p hp ⟨i, j, k, hij, hjk, hs⟩
    exact (triple_iff _ _ _).mpr (h i j k hij hjk) p hp hs

/-- The conditions on an extended sequence `g` of length `L + 1`. -/
private theorem local_iff (L : ℕ) (g : ℕ → ℕ) :
    ((∀ i < L + 1, g i ≤ i) ∧
      ∀ i j k, i < j → j < k → k < L + 1 → g i < g k ∧ g i ≤ g j) ↔
    ((∀ i < L, g i ≤ i) ∧ (∀ i, i + 1 < L → g i ≤ g (i + 1)) ∧
      (∀ i, i + 2 < L → g i < g (i + 2))) ∧ (2 ≤ L → g (L - 2) < g L) ∧ g L ≤ L := by
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨⟨fun i hi => hb i (by omega), fun i hi => (ht i (i + 1) (i + 2) (by omega) (by omega)
      (by omega)).2, fun i hi => (ht i (i + 1) (i + 2) (by omega) (by omega) (by omega)).1⟩,
      fun hL => ?_, hb L (by omega)⟩
    have := (ht (L - 2) (L - 1) L (by omega) (by omega) (by omega)).1
    exact this
  · rintro ⟨⟨hb, hm, hs⟩, hlast, hL⟩
    have mono : ∀ i j, i ≤ j → j < L → g i ≤ g j := by
      intro i j hij hj
      induction j with
      | zero => rw [show i = 0 by omega]
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega) (by omega)).trans (hm j (by omega))
    refine ⟨fun i hi => ?_, fun i j k hij hjk hk => ⟨?_, mono i j hij.le (by omega)⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hb i hi
      · exact hL
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have := hs (k - 2) (by omega)
        rw [show k - 2 + 2 = k by omega] at this
        exact lt_of_le_of_lt (mono i (k - 2) (by omega) (by omega)) this
      · exact lt_of_le_of_lt (mono i (k - 2) (by omega) (by omega)) (hlast (by omega))

private theorem good_iff {L : ℕ} (e : Fin (L + 1) → ℕ) :
    ((∀ i, e i ≤ i) ∧ ∀ p ∈ B, ¬ InvSeqContainsPattern e p) ↔
      (List.ofFn e).reverse ∈ W (L + 1) := by
  set g : ℕ → ℕ := fun i => if h : i < L + 1 then e ⟨i, h⟩ else 0 with hg
  have hge : ∀ i : Fin (L + 1), e i = g i := fun i => by simp only [hg]; rw [dite_eq_left i.2]
  rw [avoid_iff]
  have hlhs : ((∀ i, e i ≤ i) ∧ ∀ i j k : Fin (L + 1), i < j → j < k → e i < e k ∧ e i ≤ e j) ↔
      ((∀ i < L + 1, g i ≤ i) ∧
        ∀ i j k, i < j → j < k → k < L + 1 → g i < g k ∧ g i ≤ g j) := by
    simp only [hge]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 ⟨i, hi⟩, fun i j k hij hjk hk =>
        h2 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ hij hjk⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => h1 i i.2, fun i j k hij hjk => h2 i j k hij hjk k.2⟩
  rw [hlhs, local_iff, mem_W_succ]
  have hrev : (List.ofFn e).reverse = g L :: (List.ofFn fun i : Fin L => e i.castSucc).reverse := by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simp [hge]
  rw [hrev]
  set r0 := (List.ofFn fun i : Fin L => e i.castSucc).reverse with hr0
  have hlen : r0.length = L := by simp [hr0]
  have hget : ∀ j (h : j < r0.length), r0[j] = g (L - 1 - j) := by
    intro j h
    simp only [hr0, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    rw [hge]
    simp
  have hV : r0 ∈ V L ↔ (∀ i < L, g i ≤ i) ∧ (∀ i, i + 1 < L → g i ≤ g (i + 1)) ∧
      (∀ i, i + 2 < L → g i < g (i + 2)) := by
    simp only [mem_V, validR_iff, hlen, true_and, hget]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have := h1 (L - 1 - i) (by omega)
        rw [show L - 1 - (L - 1 - i) = i by omega] at this; omega
      · have := h2 (L - 2 - i) (by omega)
        rwa [show L - 1 - (L - 2 - i + 1) = i by omega,
          show L - 1 - (L - 2 - i) = i + 1 by omega] at this
      · have := h3 (L - 3 - i) (by omega)
        rwa [show L - 1 - (L - 3 - i + 2) = i by omega,
          show L - 1 - (L - 3 - i) = i + 2 by omega] at this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have := h1 (L - 1 - j) (by omega); omega
      · have := h2 (L - 1 - (j + 1)) (by omega)
        rwa [show L - 1 - (j + 1) + 1 = L - 1 - j by omega] at this
      · have := h3 (L - 1 - (j + 2)) (by omega)
        rwa [show L - 1 - (j + 2) + 2 = L - 1 - j by omega] at this
  have hlo' : lo' r0 ≤ g L ↔ (2 ≤ L → g (L - 2) < g L) := by
    match r0, hlen, hget with
    | [], hlen, _ => simp only [List.length_nil] at hlen; simp [lo']; omega
    | [_], hlen, _ => simp [lo']; simp at hlen; omega
    | b :: c :: t, hlen, hget =>
      have := hget 1 (by simp)
      simp only [List.length_cons] at hlen
      simp only [lo', List.getElem_cons_succ, List.getElem_cons_zero] at this ⊢
      rw [this, show L - 1 - 1 = L - 2 by omega]
      constructor
      · intro h _; omega
      · intro h; have := h (by omega); omega
  constructor
  · rintro ⟨hv, hl, hb⟩
    exact ⟨g L, r0, rfl, hV.mpr hv, hlo'.mpr hl, hb⟩
  · rintro ⟨x, r1, he, hv, hl, hb⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact ⟨hV.mp hv, hlo'.mp hl, hb⟩

private theorem count_eq (L : ℕ) : invSeqAvoidCount B (L + 1) = (W (L + 1)).card := by
  rw [invSeqAvoidCount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun e => ⟨(List.ofFn e.1).reverse,
    (good_iff e.1).mp e.2⟩) ⟨fun e e' h => ?_, fun l => ?_⟩)
  · exact Subtype.ext (List.ofFn_injective (List.reverse_injective (congrArg Subtype.val h)))
  · obtain ⟨l, hl⟩ := l
    have hlen : l.reverse.length = L + 1 := by
      obtain ⟨x, r0, rfl, hr0, -, -⟩ := mem_W_succ.mp hl
      simp [(mem_V.mp hr0).1]
    let e : Fin (L + 1) → ℕ := fun i => l.reverse[i.val]
    have he : List.ofFn e = l.reverse := by
      apply List.ext_getElem (by simp [hlen]); intro i h1 h2; rw [List.getElem_ofFn]
    refine ⟨⟨e, (good_iff e).mpr (by rw [he, List.reverse_reverse]; exact hl)⟩, ?_⟩
    exact Subtype.ext (by simp only; rw [he, List.reverse_reverse])

/-! ### Generating functions -/

private theorem card_V_small : (V 0).card = 1 ∧ (V 1).card = 1 ∧ (V 2).card = 2 ∧
    (V 3).card = 4 := by decide

private theorem card_W_small : (W 1).card = 1 ∧ (W 2).card = 2 ∧ (W 3).card = 4 := by decide

/-- The generating function of the valid sequences. -/
private noncomputable def P : ℚ⟦X⟧ := PowerSeries.mk fun n => ((V n).card : ℚ)

private theorem P_eq : P = 1 + X * P + X ^ 2 * P ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp [P, card_V_small.1]
  · rw [map_add, map_add, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_X_pow_mul',
      ite_eq_right (by omega)]
    simp [P, card_V_small.1, card_V_small.2.1]
  · rw [map_add, map_add, show m + 1 + 1 = m + 2 by ring, coeff_X_pow_mul', ite_eq_left (by omega),
      Nat.add_sub_cancel, show m + 2 = (m + 1) + 1 by ring, coeff_succ_X_mul, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [P, coeff_mk, coeff_one, show m + 1 + 1 ≠ 0 by omega, ite_false, zero_add]
    rw [card_V_succ_succ m]
    push_cast
    rfl

private theorem G_eq : (1 + X) * invSeqAvoidGF B = (2 - X) * P - 2 := by
  ext n
  rcases n with _ | n
  · have h0 := (coeff_invSeqAvoidGF B 0).1
    simp only [coeff_zero_eq_constantCoeff] at h0
    simp [P, card_V_small.1, h0]
  · have hG (k : ℕ) : coeff (k + 1) (invSeqAvoidGF B) = ((W (k + 1)).card : ℚ) := by
      rw [(coeff_invSeqAvoidGF B k).2, count_eq]
    simp only [add_mul, one_mul, sub_mul, map_add, map_sub, coeff_succ_X_mul, hG, P, coeff_mk]
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_C,
      ite_eq_right (by omega), coeff_mk]
    rcases n with _ | _ | _ | m
    · have h0 := (coeff_invSeqAvoidGF B 0).1
      rw [h0]
      norm_num [card_W_small, card_V_small]
    · rw [hG 0]; norm_num [card_W_small, card_V_small]
    · rw [hG 1]; norm_num [card_W_small, card_V_small]
    · rw [hG (m + 2)]
      have h := key m
      rw [sub_zero]
      exact_mod_cast h

end invSeqAvoidGF_nine_patterns

open invSeqAvoidGF_nine_patterns in
/-- **Inversion sequences avoiding nine patterns.** Let
$B = \{000, 010, 100, 101, 102, 110, 120, 201, 210\}$, where a pattern is written as a digit
string ($101$ is the triple $(1, 0, 1)$), and let
$F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n \in \mathbb{Q}[[x]]$ be the generating function of the
inversion sequences avoiding every pattern in $B$. For every power series $s \in \mathbb{Q}[[x]]$
with constant term $1$ and $s^2 = 1 - 2x - 3x^2$,
$$2x^2(1 + x) F_B(x) = 2 - 3x - 3x^2 + (x - 2) s.$$

This is the closed form
$F_B(x) = (2 - 3x - 3x^2 + (x - 2)\sqrt{1 - 2x - 3x^2}) / (2x^2(1 + x))$ with the denominator
cleared, $s$ standing for $\sqrt{1 - 2x - 3x^2}$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 22 (`integers-2024-A76-thm-22`). -/
public theorem invSeqAvoidGF_nine_patterns :
    ∀ s : ℚ⟦X⟧, constantCoeff s = 1 → s ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
      2 * X ^ 2 * (1 + X) *
          invSeqAvoidGF ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
            ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)) =
        2 - 3 * X - 3 * X ^ 2 + (X - 2) * s := by
  intro s hs0 hs2
  set s' : ℚ⟦X⟧ := 1 - X - 2 * X ^ 2 * P with hs'
  have hs'2 : s' ^ 2 = 1 - 2 * X - 3 * X ^ 2 := by
    rw [hs']
    linear_combination (-4 * X ^ 2) * P_eq
  have hne : s + s' ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hs', hs0] at this
  have hss : s = s' := by
    have h : (s - s') * (s + s') = 0 := by linear_combination hs2 - hs'2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)
  rw [hss, hs']
  linear_combination (2 * X ^ 2) * G_eq

end MetaMathlibExt
