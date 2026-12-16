/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RepetendTable.DigitDifference
import MathlibExt.NumberTheory.RepetendTable.TwoRowColumns
import MathlibExt.NumberTheory.RepetendTable.LastDigit
import MathlibExt.NumberTheory.RepetendTable.OrderCount

/-!
# Distinct columns in repetend tables with at most three rows

`MetaMathlibExt.repetend_columns_ne_of_card_le_three` states that a nonempty repetend table
with at most three rows has pairwise distinct columns.

Statements from R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem small_bases_card_eq_units (n L : ℕ) [NeZero n] (hn : 1 < n) :
    ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L).card =
      (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = L).card := by
  classical
  let : Fact (1 < n) := ⟨hn⟩
  symm
  refine Finset.card_bij (fun u _ => (u : ZMod n).val) ?_ ?_ ?_
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt _⟩,
      ZMod.val_coe_unit_coprime u, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr fun h => u.ne_zero (by
        rw [← ZMod.natCast_zmod_val (u : ZMod n), h, Nat.cast_zero])
    · simpa only [ZMod.natCast_zmod_val, orderOf_units] using (Finset.mem_filter.mp hu).2
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective n h)
  · intro b hb
    obtain ⟨hbI, hbC, hbO⟩ := Finset.mem_filter.mp hb
    refine ⟨ZMod.unitOfCoprime b hbC, ?_, ?_⟩
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← orderOf_units,
        ZMod.coe_unitOfCoprime] using hbO
    · rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (Finset.mem_Ico.mp hbI).2]

private theorem period_of_totient_le_two (L : ℕ) (hL : 2 < L) (hφ : L.totient ≤ 2) :
    L = 3 ∨ L = 4 ∨ L = 6 := by
  have hφ2 : L.totient = 2 := by
    have hpos := Nat.totient_pos.mpr (by omega : 0 < L)
    have heven := Nat.totient_even (by omega : 3 ≤ L)
    obtain ⟨k, hk⟩ := heven
    omega
  have hprime (p : ℕ) (hp : p.Prime) (hpL : p ∣ L) : p = 2 ∨ p = 3 := by
    have h := Nat.le_of_dvd (by omega : 0 < L.totient) (Nat.totient_dvd_of_dvd hpL)
    rw [Nat.totient_prime hp] at h
    have := hp.two_le
    omega
  have hdiv : 3 ∣ L ∨ 4 ∣ L := by
    obtain ⟨p, hp, hpL⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
    rcases hprime p hp hpL with rfl | rfl
    · obtain ⟨m, rfl⟩ := hpL
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      rcases hprime q hq (dvd_mul_of_dvd_right hqm 2) with rfl | rfl
      · exact Or.inr (by obtain ⟨k, rfl⟩ := hqm; exact ⟨k, by ring⟩)
      · exact Or.inl (dvd_mul_of_dvd_right hqm 2)
    · exact Or.inl hpL
  rcases hdiv with h3 | h4
  · have h := Nat.eq_or_eq_of_totient_eq_totient h3 (by rw [hφ2]; decide)
    omega
  · have h := Nat.eq_or_eq_of_totient_eq_totient h4 (by rw [hφ2]; decide)
    rcases h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · have h8 : L = 8 := by omega
      have : Nat.totient 8 = 4 := by decide
      rw [h8] at hφ2
      omega

private theorem six_middle_sum_impossible (n b c r₁ s₁ r₄ s₄ d₁ d₄ : ℤ)
    (hn : 0 < n) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : c - b ≠ 0)
    (hr : n * r₁ = b ^ 2 - n + c) (hs : n * s₁ = c ^ 2 - n + b)
    (hr₄ : r₄ = b - 1 - r₁) (hs₄ : s₄ = c - 1 - s₁)
    (h₁ : n * d₁ = (c - b) * (b + c - 1))
    (h₄ : n * d₄ = (c - b) * (n - b - c + 1))
    (hD : d₁ = d₄ ∨ d₁ = -d₄) (hS : r₁ + s₁ = r₄ + s₄) : False := by
  rcases hD with hD | hD
  · have hz : (c - b) * (2 * b + 2 * c - n - 2) = 0 := by
      linear_combination -h₁ + h₄ + n * hD
    have he := (mul_eq_zero.mp hz).resolve_left hd
    have he' : 2 * (r₁ + s₁) = b + c - 2 := by omega
    have hbc1 : 4 * b * c = 4 := by
      linear_combination 2 * hr + 2 * hs - n * he' + (b + c + 2) * he
    have hbc4 : 4 ≤ b * c := by
      calc
        4 = 2 * 2 := by norm_num
        _ ≤ b * c := mul_le_mul hb hc (by omega) (by omega)
    rw [mul_assoc] at hbc1
    omega
  · have hz : (c - b) * n = 0 := by linear_combination -h₁ - h₄ + n * hD
    have := (mul_eq_zero.mp hz).resolve_left hd
    omega

private theorem six_difference_eq (n b c d x : ℤ) (hn : 0 < n)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : d ≠ 0)
    (hx : n * x = d * (b + c - 1)) (he : x = d ∨ x = -d) : b + c - 1 = n := by
  rcases he with he | he
  · have hz : d * (b + c - 1 - n) = 0 := by linear_combination -hx + n * he
    have := (mul_eq_zero.mp hz).resolve_left hd
    omega
  · have hz : d * (b + c - 1 + n) = 0 := by linear_combination -hx + n * he
    have := (mul_eq_zero.mp hz).resolve_left hd
    omega

private theorem six_difference_ne (n b c d x : ℤ) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hbn : b < n) (hcn : c < n) (hd : d ≠ 0)
    (hx : n * x = d * (n - b - c + 1)) : x ≠ d ∧ x ≠ -d := by
  constructor
  · intro he
    have hz : d * (1 - b - c) = 0 := by linear_combination -hx + n * he
    have := (mul_eq_zero.mp hz).resolve_left hd
    omega
  · intro he
    have hz : d * (2 * n - b - c + 1) = 0 := by linear_combination -hx + n * he
    have := (mul_eq_zero.mp hz).resolve_left hd
    omega

private theorem six_sum_difference (n b c r₁ s₁ r₂ s₂ : ℤ) (hn : n ≠ 0)
    (hr₁ : n * r₁ = b ^ 2 - n + c) (hs₁ : n * s₁ = c ^ 2 - n + b)
    (hr₂ : n * r₂ = b * (n - c) - n + 1) (hs₂ : n * s₂ = c * (n - b) - n + 1)
    (he : b + c - 1 = n) : r₁ + s₁ = r₂ + s₂ + 2 := by
  have hz : n * (r₁ + s₁ - r₂ - s₂ - 2) = 0 := by
    linear_combination hr₁ + hs₁ - hr₂ - hs₂ + (b + c + 2) * he
  have := (mul_eq_zero.mp hz).resolve_left hn
  omega

private theorem six_last_pair_impossible (n b c r₁ s₁ r₂ s₂ r₄ s₄ r₅ s₅ d₄ : ℤ)
    (hd : c - b ≠ 0) (hr₄ : r₄ = b - 1 - r₁) (hs₄ : s₄ = c - 1 - s₁)
    (hr₅ : r₅ = b - 1 - r₂) (hs₅ : s₅ = c - 1 - s₂)
    (h₄ : n * d₄ = (c - b) * (n - b - c + 1)) (hD : d₄ = 0)
    (hS : r₄ + s₄ = r₅ + s₅)
    (hsum : b + c - 1 = n → r₁ + s₁ = r₂ + s₂ + 2) : False := by
  have hz : (c - b) * (n - b - c + 1) = 0 := by rw [← h₄, hD, mul_zero]
  have he := (mul_eq_zero.mp hz).resolve_left hd
  have := hsum (by omega)
  omega

private theorem six_column_relations (n b c : ℕ) (r : ℕ → ℕ → ℤ)
    (C : ℕ → Multiset ℕ) (hn : 1 < n) (hb2 : 2 ≤ b) (hc2 : 2 ≤ c)
    (hbn : b < n) (hcn : c < n) (hbc : b ≠ c)
    (hformb : r b 0 = 0 ∧ (n : ℤ) * r b 1 = (b : ℤ) ^ 2 - n + c ∧
      (n : ℤ) * r b 2 = (b : ℤ) * (n - c) - n + 1 ∧ r b 3 = b - 1 ∧
      r b 4 = b - 1 - r b 1 ∧ r b 5 = b - 1 - r b 2)
    (hformc : r c 0 = 0 ∧ (n : ℤ) * r c 1 = (c : ℤ) ^ 2 - n + b ∧
      (n : ℤ) * r c 2 = (c : ℤ) * (n - b) - n + 1 ∧ r c 3 = c - 1 ∧
      r c 4 = c - 1 - r c 1 ∧ r c 5 = c - 1 - r c 2)
    (hraw : ∀ i j, C i = C j → (r c i - r b i = r c j - r b j ∨
      r c i - r b i = -(r c j - r b j)) ∧ r b i + r c i = r b j + r c j) :
    (C 1 ≠ C 2 ∧ C 2 ≠ C 4 ∧ C 1 ≠ C 4 ∧ C 4 ≠ C 5) ∧
      r c 0 - r b 0 = 0 ∧ r c 1 - r b 1 ≠ 0 ∧ r c 2 - r b 2 = (c : ℤ) - b ∧
      r c 3 - r b 3 = (c : ℤ) - b ∧ r c 5 - r b 5 = 0 := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hbZ : (2 : ℤ) ≤ b := by exact_mod_cast hb2
  have hcZ : (2 : ℤ) ≤ c := by exact_mod_cast hc2
  have hbnZ : (b : ℤ) < n := by exact_mod_cast hbn
  have hcnZ : (c : ℤ) < n := by exact_mod_cast hcn
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := hformb
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := hformc
  let D (k : ℕ) := r c k - r b k
  let S (k : ℕ) := r b k + r c k
  have hd : (c : ℤ) - b ≠ 0 := sub_ne_zero.mpr (Int.ofNat_injective.ne hbc.symm)
  have hD0 : D 0 = 0 := by simp [D, hr0, hs0]
  have hD2 : D 2 = (c : ℤ) - b := by
    apply mul_left_cancel₀ hnZ.ne'
    dsimp only [D]
    linear_combination hs2 - hr2
  have hD3 : D 3 = (c : ℤ) - b := by simp [D, hr3, hs3]
  have hD5 : D 5 = 0 := by dsimp only [D] at hD2 ⊢; omega
  have hD1 : (n : ℤ) * D 1 = ((c : ℤ) - b) * ((b : ℤ) + c - 1) := by
    dsimp only [D]
    linear_combination hs1 - hr1
  have hD4 : (n : ℤ) * D 4 = ((c : ℤ) - b) * ((n : ℤ) - b - c + 1) := by
    dsimp only [D]
    linear_combination (n : ℤ) * (hs4 - hr4) - hs1 + hr1
  have hD1ne : D 1 ≠ 0 := by
    intro h
    have hz : ((c : ℤ) - b) * ((b : ℤ) + c - 1) = 0 := by rw [← hD1, h, mul_zero]
    have := (mul_eq_zero.mp hz).resolve_left hd
    omega
  have hmatch (i j : ℕ) (h : C i = C j) : (D i = D j ∨ D i = -D j) ∧ S i = S j :=
    hraw i j h
  have hsum12 (he : (b : ℤ) + c - 1 - n = 0) : S 1 = S 2 + 2 :=
    six_sum_difference n b c (r b 1) (r c 1) (r b 2) (r c 2)
      hnZ.ne' hr1 hs1 hr2 hs2 (by omega)
  have h12 (h : C 1 = C 2) : False := by
    obtain ⟨hD, hS⟩ := hmatch 1 2 h
    rw [hD2] at hD
    have he := six_difference_eq n b c ((c : ℤ) - b) (D 1)
      hnZ hbZ hcZ hd hD1 hD
    have := hsum12 (by omega)
    omega
  have h24 (h : C 2 = C 4) : False := by
    have hne := six_difference_ne n b c ((c : ℤ) - b) (D 4)
      hbZ hcZ hbnZ hcnZ hd hD4
    have he := (hmatch 2 4 h).1
    rw [hD2] at he
    rcases he with he | he
    · exact hne.1 he.symm
    · exact hne.2 (by omega)
  have h14 (h : C 1 = C 4) : False := by
    obtain ⟨hD, hS⟩ := hmatch 1 4 h
    exact six_middle_sum_impossible n b c (r b 1) (r c 1) (r b 4) (r c 4) (D 1) (D 4)
      hnZ hbZ hcZ hd hr1 hs1 hr4 hs4 hD1 hD4 hD hS
  have h45 (h : C 4 = C 5) : False := by
    obtain ⟨hD, hS⟩ := hmatch 4 5 h
    rw [hD5, neg_zero, or_self] at hD
    exact six_last_pair_impossible n b c (r b 1) (r c 1) (r b 2) (r c 2)
      (r b 4) (r c 4) (r b 5) (r c 5) (D 4) hd hr4 hs4 hr5 hs5 hD4 hD hS
      (fun he => hsum12 (by omega))
  exact ⟨⟨h12, h24, h14, h45⟩, hD0, hD1ne, hD2, hD3, hD5⟩

private theorem six_ordered_indices (i j : ℕ) (hj : j < 6) (hij : i < j) :
    i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨ i = 0 ∧ j = 4 ∨
    i = 0 ∧ j = 5 ∨ i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨
    i = 1 ∧ j = 5 ∨ i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 4 ∨ i = 2 ∧ j = 5 ∨
    i = 3 ∧ j = 4 ∨ i = 3 ∧ j = 5 ∨ i = 4 ∧ j = 5 := by
  have hi : i < 6 := lt_trans hij hj
  interval_cases i <;> interval_cases j <;> simp_all

private theorem six_columns_ne_of_digit_formulas (n b c : ℕ) (r : ℕ → ℕ → ℤ)
    (C : ℕ → Multiset ℕ) (hn : 1 < n) (hb2 : 2 ≤ b) (hc2 : 2 ≤ c)
    (hbn : b < n) (hcn : c < n) (hbc : b ≠ c)
    (hformb : r b 0 = 0 ∧ (n : ℤ) * r b 1 = (b : ℤ) ^ 2 - n + c ∧
      (n : ℤ) * r b 2 = (b : ℤ) * (n - c) - n + 1 ∧ r b 3 = b - 1 ∧
      r b 4 = b - 1 - r b 1 ∧ r b 5 = b - 1 - r b 2)
    (hformc : r c 0 = 0 ∧ (n : ℤ) * r c 1 = (c : ℤ) ^ 2 - n + b ∧
      (n : ℤ) * r c 2 = (c : ℤ) * (n - b) - n + 1 ∧ r c 3 = c - 1 ∧
      r c 4 = c - 1 - r c 1 ∧ r c 5 = c - 1 - r c 2)
    (hr1lt : r b 1 < b - 1) (hs1lt : r c 1 < c - 1)
    (hlastb : 0 < r b 5) (hlastc : 0 < r c 5) (hnonneg : ∀ a k, 0 ≤ r a k)
    (hraw : ∀ i j, C i = C j → (r c i - r b i = r c j - r b j ∨
      r c i - r b i = -(r c j - r b j)) ∧ r b i + r c i = r b j + r c j) :
    ∀ i < 6, ∀ j < 6, i ≠ j → C i ≠ C j := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := hformb
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := hformc
  obtain ⟨⟨h12, h24, h14, h45⟩, hD0, hD1ne, hD2, hD3, hD5⟩ :=
    six_column_relations n b c r C hn hb2 hc2 hbn hcn hbc
      ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ hraw
  have hd : (c : ℤ) - b ≠ 0 := sub_ne_zero.mpr (Int.ofNat_injective.ne hbc.symm)
  have hmatch := hraw
  have hsorted (i j : ℕ) (hj : j < 6) (hij : i < j) : C i ≠ C j := by
    have hpairs := six_ordered_indices i j hj hij
    rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h
      have := (hmatch 0 1 h).1
      rw [hD0] at this
      omega
    · intro h
      have := (hmatch 0 2 h).1
      rw [hD0, hD2] at this
      omega
    · intro h
      have := (hmatch 0 3 h).1
      rw [hD0, hD3] at this
      omega
    · intro h
      have he := (hmatch 0 4 h).2
      have := hnonneg c 4
      omega
    · intro h
      have he := (hmatch 0 5 h).2
      have := add_pos hlastb hlastc
      omega
    · exact h12
    · intro h
      have he := (hmatch 1 3 h).2
      omega
    · exact h14
    · intro h
      have := (hmatch 1 5 h).1
      rw [hD5] at this
      omega
    · intro h
      have he := (hmatch 2 3 h).2
      omega
    · exact h24
    · intro h
      have := (hmatch 2 5 h).1
      rw [hD2, hD5] at this
      omega
    · intro h
      have he := (hmatch 3 4 h).2
      have := hnonneg b 1
      have := hnonneg c 1
      omega
    · intro h
      have := (hmatch 3 5 h).1
      rw [hD3, hD5] at this
      omega
    · exact h45
  intro i hi j hj hij
  exact (lt_or_gt_of_ne hij).elim (hsorted i j hj) (fun h => (hsorted j i hi h).symm)

private theorem columns_ne_of_card_two_six (n : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    B.card = 2 → ∀ i < 6, ∀ j < 6, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  classical
  intro B hcard
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨hbI, hbC, hbO⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb1, hbn⟩ := Finset.mem_Ico.mp hbI
  have hn : 1 < n := by omega
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨hn⟩
  let u := ZMod.unitOfCoprime b hbC
  have hu : (u : ZMod n) = b := ZMod.coe_unitOfCoprime b hbC
  have huO : orderOf u = 6 := by rw [← orderOf_units, hu, hbO]
  have hrow (v : (ZMod n)ˣ) (hv : orderOf v = 6) : (v : ZMod n).val ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt _⟩,
      ZMod.val_coe_unit_coprime v, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr fun h => v.ne_zero (by
        rw [← ZMod.natCast_zmod_val (v : ZMod n), h, Nat.cast_zero])
    · simpa only [ZMod.natCast_zmod_val, orderOf_units] using hv
  let c := ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val
  have hcU : (c : ZMod n) = ↑(u⁻¹) := ZMod.natCast_zmod_val _
  have hc : c ∈ B := hrow _ (by rw [orderOf_inv, huO])
  obtain ⟨hcI, hcC, hcO⟩ := Finset.mem_filter.mp hc
  obtain ⟨hc1, hcn⟩ := Finset.mem_Ico.mp hcI
  have hbc : b ≠ c := by
    intro h
    have hui : u = u⁻¹ := Units.ext (by rw [hu, ← hcU, h])
    have h2 : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      calc
        u ^ 2 = u * u := pow_two _
        _ = u * u⁻¹ := congrArg (u * ·) hui
        _ = 1 := mul_inv_cancel u)
    rw [huO] at h2
    norm_num at h2
  have hB : B = {b, c} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
    (by rw [hcard, Finset.card_pair hbc])).symm
  have hn2 : n ≠ 2 := by
    intro h
    have : b = 1 := by omega
    simp [this] at hbO
  have hneg : orderOf (-1 : (ZMod n)ˣ) = 2 := by
    simp only [Units.orderOf_neg_one, ringChar.eq (ZMod n) n, hn2, ↓reduceIte]
  have hsq : orderOf (u ^ 2) = 3 := by
    rw [orderOf_pow, huO]
    decide
  have hv : orderOf ((-1 : (ZMod n)ˣ) * u ^ 2) = 6 := by
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hneg, hsq]; decide), hneg, hsq]
  have hvrow := hrow _ hv
  rw [hB, Finset.mem_insert, Finset.mem_singleton] at hvrow
  have hu3 : u ^ 3 = -1 := by
    rcases hvrow with hvb | hvc
    · have he : (-1 : (ZMod n)ˣ) * u ^ 2 = u := Units.ext (by
        apply ZMod.val_injective n
        simpa only [hu, ZMod.val_cast_of_lt hbn] using hvb)
      have he' : -u = 1 := by
        have := congrArg (· * u⁻¹) he
        simpa [pow_succ, mul_assoc] using this
      have he'' : u = -1 := neg_eq_iff_eq_neg.mp he'
      rw [he'', hneg] at huO
      norm_num at huO
    · have he : (-1 : (ZMod n)ˣ) * u ^ 2 = u⁻¹ := Units.ext (by
        apply ZMod.val_injective n
        exact hvc)
      have := congrArg (· * u) he
      have he' : -(u ^ 3) = 1 := by simpa [pow_succ, mul_assoc] using this
      exact neg_eq_iff_eq_neg.mp he'
  have hu2 : u ^ 2 = -u⁻¹ := by
    have h := congrArg (· * u⁻¹) hu3
    simpa [pow_succ, mul_assoc] using h
  have hu4 : u ^ 4 = -u := by rw [pow_succ, hu3]; simp
  have hu5 : u ^ 5 = u⁻¹ := by
    rw [show 5 = 3 + 2 by decide, pow_add, hu3, hu2]
    simp
  have hu6 : u ^ 6 = 1 := huO ▸ pow_orderOf_eq_one u
  have hb2 : 2 ≤ b := by
    have : b ≠ 1 := by rintro rfl; simp at hbO
    omega
  have hc2 : 2 ≤ c := by
    have : c ≠ 1 := by intro h; simp [h] at hcO
    omega
  let r (a k : ℕ) : ℤ := (a ^ (k + 1) / n % a : ℕ)
  have hstep (a k : ℕ) (ha : a < n) (hcop : Nat.Coprime a n) :
      (n : ℤ) * r a k + (a ^ (k + 1) % n : ℕ) =
      (a : ℤ) * (a ^ k % n : ℕ) := by
    have h := repetend_digit_sub_eq n a 1 0 k 0 (by omega) hcop
    simp only [Nat.zero_mul, pow_zero, pow_one, Nat.zero_add,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt hn, Nat.zero_mod,
      Nat.cast_zero, Nat.cast_one, one_mul, mul_zero, sub_self, zero_sub] at h
    dsimp only [r]
    linear_combination -h
  have hpow (k : ℕ) : b ^ k % n = (((u ^ k : (ZMod n)ˣ) : ZMod n)).val := by
    rw [Units.val_pow_eq_pow_val, hu, ← Nat.cast_pow, ZMod.val_natCast]
  have hcpow (k : ℕ) : c ^ k % n = (((u⁻¹ ^ k : (ZMod n)ˣ) : ZMod n)).val := by
    rw [Units.val_pow_eq_pow_val, ← hcU, ← Nat.cast_pow, ZMod.val_natCast]
  have hb0 : (b : ZMod n) ≠ 0 := hu ▸ u.ne_zero
  have hc0 : (c : ZMod n) ≠ 0 := hcU.symm ▸ (u⁻¹).ne_zero
  have hres : b ^ 2 % n = n - c ∧ b ^ 3 % n = n - 1 ∧ b ^ 4 % n = n - b ∧
      b ^ 5 % n = c ∧ b ^ 6 % n = 1 := by
    simp only [hpow, hu2, hu3, hu4, hu5, hu6, Units.val_neg, Units.val_one,
      ← hcU, hu, ZMod.neg_val, hb0, hc0, one_ne_zero, ↓reduceIte,
      ZMod.val_cast_of_lt hbn, ZMod.val_cast_of_lt hcn, ZMod.val_one, and_self]
  have hcres : c ^ 2 % n = n - b ∧ c ^ 3 % n = n - 1 ∧ c ^ 4 % n = n - c ∧
      c ^ 5 % n = b ∧ c ^ 6 % n = 1 := by
    simp only [hcpow, inv_pow, hu2, hu3, hu4, hu5, hu6, inv_neg, inv_inv, inv_one,
      Units.val_neg, Units.val_one, ← hcU, hu, ZMod.neg_val, hb0, hc0, one_ne_zero,
      ↓reduceIte, ZMod.val_cast_of_lt hbn, ZMod.val_cast_of_lt hcn, ZMod.val_one, and_self]
  have hformula (a d : ℕ) (ha : a < n) (hd : d < n) (hcop : Nat.Coprime a n)
      (hh : a ^ 2 % n = n - d ∧ a ^ 3 % n = n - 1 ∧ a ^ 4 % n = n - a ∧
        a ^ 5 % n = d ∧ a ^ 6 % n = 1) :
      r a 0 = 0 ∧ (n : ℤ) * r a 1 = (a : ℤ) ^ 2 - n + d ∧
        (n : ℤ) * r a 2 = (a : ℤ) * (n - d) - n + 1 ∧
        r a 3 = a - 1 ∧ r a 4 = a - 1 - r a 1 ∧ r a 5 = a - 1 - r a 2 := by
    obtain ⟨h2, h3, h4, h5, h6⟩ := hh
    have h1 := hstep a 1 ha hcop
    have h2' := hstep a 2 ha hcop
    have h3' := hstep a 3 ha hcop
    have h4' := hstep a 4 ha hcop
    have h5' := hstep a 5 ha hcop
    simp only [Nat.reduceAdd, h2, h3, h4, h5, h6, pow_one, Nat.mod_eq_of_lt ha,
      Nat.cast_sub (le_of_lt hd), Nat.cast_sub (le_of_lt ha), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at h1 h2' h3' h4' h5'
    refine ⟨by simp only [r, Nat.zero_add, pow_one, Nat.div_eq_of_lt ha, Nat.zero_mod,
      Nat.cast_zero], by linear_combination h1,
      by linear_combination h2', ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0)
      linear_combination h3'
    · apply mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0)
      linear_combination h1 + h4'
    · apply mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0)
      linear_combination h2' + h5'
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := hformula b c hbn hcn hbC hres
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := hformula c b hcn hbn hcC hcres
  have hlastb : 0 < r b 5 := by
    have h := repetend_last_digit_ne_zero n b hn hb2 hbC
    simp only [hbO] at h
    change 0 < ((b ^ (5 + 1) / n % b : ℕ) : ℤ)
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero h)
  have hlastc : 0 < r c 5 := by
    have h := repetend_last_digit_ne_zero n c hn hc2 hcC
    simp only [hcO] at h
    change 0 < ((c ^ (5 + 1) / n % c : ℕ) : ℤ)
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero h)
  have hnonneg (a k : ℕ) : 0 ≤ r a k := by dsimp only [r]; positivity
  have hnminus (a : ℕ) (ha : a < n) (ho : orderOf (a : ZMod n) = 6) : a + 1 < n := by
    by_contra h
    have he : a = n - 1 := by omega
    have hcast : (a : ZMod n) = -1 := by
      rw [he, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have h2 : (a : ZMod n) ^ 2 = 1 := by rw [hcast]; ring
    have := orderOf_dvd_of_pow_eq_one h2
    rw [ho] at this
    norm_num at this
  have hbsmall := hnminus b hbn hbO
  have hcsmall := hnminus c hcn hcO
  have hfirstlt (a d : ℕ) (ha : 2 ≤ a) (han : a + 1 < n) (hd : d < n)
      (h : (n : ℤ) * r a 1 = (a : ℤ) ^ 2 - n + d) : r a 1 < a - 1 := by
    have hn4 : 4 ≤ n := by omega
    have hprod : 0 ≤ ((a : ℤ) - 2) * ((n : ℤ) - a - 2) :=
      mul_nonneg (by omega) (by omega)
    have hbound : (n : ℤ) * r a 1 < (n : ℤ) * ((a : ℤ) - 1) := by
      nlinarith only [h, hprod, hn4, hd]
    exact (mul_lt_mul_iff_right₀ (by omega : (0 : ℤ) < n)).mp hbound
  have hr1lt := hfirstlt b c hb2 hbsmall hcn hr1
  have hs1lt := hfirstlt c b hc2 hcsmall hbn hs1
  let C (k : ℕ) := B.val.map fun a => a ^ (k + 1) / n % a
  have hmatch (i j : ℕ) (h : C i = C j) : (r c i - r b i = r c j - r b j ∨
      r c i - r b i = -(r c j - r b j)) ∧ r b i + r c i = r b j + r c j := by
    have hm := repetend_digit_diff_of_columns_eq n 6 b c i j hcard hb hc hbc h
    refine ⟨hm.1, ?_⟩
    have hsum := congrArg (fun s : Multiset ℕ => (s.sum : ℤ)) h
    simp only [C, hB, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hbc),
      Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_add] at hsum
    exact hsum
  exact six_columns_ne_of_digit_formulas n b c r C hn hb2 hc2 hbn hcn hbc
    ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩
    hr1lt hs1lt hlastb hlastc hnonneg hmatch

/-- **Repetend tables with at most three rows have no matched columns.** For natural numbers $n$
and $L$, let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative
order $L$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. If there are at least one and at most three
rows, then for all distinct $i, j < L$ columns $i$ and $j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 12 (`integers-2025-A26-thm-12`). -/
public theorem repetend_columns_ne_of_card_le_three (n L : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    1 ≤ B.card → B.card ≤ 3 → ∀ i < L, ∀ j < L, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hpos hle
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hodd : B.card = 1 ∨ B.card = 3
  · exact repetend_columns_ne_of_card_eq_one_or_three n L hodd
  have htwo : B.card = 2 := by omega
  by_cases hshort : L ≤ 2
  · exact repetend_columns_ne_of_le_two n L hshort hB
  obtain ⟨b, hb⟩ := hB
  have hbI := (Finset.mem_filter.mp hb).1
  have hn : 1 < n := lt_of_le_of_lt (Finset.mem_Ico.mp hbI).1 (Finset.mem_Ico.mp hbI).2
  let : NeZero n := ⟨by omega⟩
  have hcount : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = L).card = 2 :=
    (small_bases_card_eq_units n L hn).symm.trans htwo
  have hφ : L.totient ≤ 2 := by
    have h := totient_dvd_card_orderOf_eq L n
    rw [hcount] at h
    exact Nat.le_of_dvd (by decide) h
  rcases period_of_totient_le_two L (by omega) hφ with rfl | rfl | rfl
  · exact repetend_columns_ne_of_card_two_of_three n htwo
  · exact repetend_columns_ne_of_card_two_of_four n htwo
  · exact columns_ne_of_card_two_six n htwo

end

end MetaMathlibExt
