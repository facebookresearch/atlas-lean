/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSymmetricFunctions

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.VanDerWaerdenAP

/-!
# Vanishing of the sum-plus-product families

The family with coefficient $+1$ is vanishing modulo 2, 3, 4 and 8, only 1-vanishing modulo 6,
and fails to be 1-vanishing at every other modulus greater than 1. The family with coefficient
$-1$ is vanishing modulo prime powers. Modulo 6, neither sign is 2-vanishing: on the repeating
word $(1,3,5,3)$, every block of length at least two has product 3, so both signs have the same
block values, and no two adjacent equal-length blocks both vanish.

## References

* Arie Bialostocki and Vladyslav Oles, *On Generalizing the Van Der Waerden Theorem to Some
  Symmetric Functions*, INTEGERS 26 (2026), Article A25, pp. 1–12, Theorems 3–4 and Lemma 4
  (<https://math.colgate.edu/~integers/aa25/aa25.pdf>). We use the periodic word of Lemma 4
  and check adjacent blocks by reduction to a finite table rather than by a parity argument.
* Arie Bialostocki and Paul Dierker, *Zero sum Ramsey theorems*, Congressus Numerantium 70
  (1990), pp. 119–130, Theorems 3.5(a) and 3.6. Bialostocki and Oles credit Noga Alon's
  coloring idea via Theorem 3.5(a) in their treatment of modulus 3, and cite Theorem 3.6
  for the prime moduli congruent to 1 modulo 4 in their classification.
-/

namespace MetaMathlibExt
namespace sumAddMulProd_one_classification

private def blockSum {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) : ZMod n :=
  ∑ i ∈ Finset.range l, a (s + i)

private def blockProd {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) : ZMod n :=
  ∏ i ∈ Finset.range l, a (s + i)

private theorem blockSum_add {n : ℕ} (a : ℕ → ZMod n) (s l k : ℕ) :
    blockSum a s (l + k) = blockSum a s l + blockSum a (s + l) k := by
  simp [blockSum, Finset.sum_range_add, Nat.add_assoc]

private theorem blockProd_add {n : ℕ} (a : ℕ → ZMod n) (s l k : ℕ) :
    blockProd a s (l + k) = blockProd a s l * blockProd a (s + l) k := by
  simp [blockProd, Finset.prod_range_add, Nat.add_assoc]

private def blockValue {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) : ZMod n :=
  blockSum a s l + blockProd a s l

private theorem family_eq_blockValue {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) :
    sumAddMulProdFamily 1 l (fun i => a (s + i)) = blockValue a s l := by
  unfold sumAddMulProdFamily blockValue blockSum blockProd
  rw [one_mul, Fin.sum_univ_eq_sum_range (fun i => a (s + i)),
    Fin.prod_univ_eq_prod_range (fun i => a (s + i))]

private theorem not_one_of_word {n : ℕ} (a : ℕ → ZMod n)
    (h : ∀ s l, 2 ≤ l → blockValue a s l ≠ 0) :
    ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod n)) := by
  intro ha
  obtain ⟨l, hl, s, hs⟩ := ha a
  exact h s l hl (by simpa [family_eq_blockValue] using hs 0 Nat.zero_lt_one)

private theorem not_one_of_dvd {d n : ℕ} (hd : d ∣ n)
    (h : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod d))) :
    ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod n)) := by
  let f := ZMod.castHom hd (ZMod d)
  intro hn
  apply h
  intro a
  let b (i : ℕ) := (ZMod.castHom_surjective hd (a i)).choose
  have hb (i : ℕ) : f (b i) = a i := (ZMod.castHom_surjective hd (a i)).choose_spec
  obtain ⟨l, hl, s, hs⟩ := hn b
  refine ⟨l, hl, s, fun j hj => ?_⟩
  simpa [sumAddMulProdFamily, map_sum, map_prod, hb] using congrArg f (hs j hj)

private def repeatWord {n p : ℕ} [NeZero p] (w : Fin p → ZMod n) (i : ℕ) : ZMod n :=
  w (Fin.ofNat p i)

private theorem repeatWord_add {n p : ℕ} [NeZero p] (w : Fin p → ZMod n) (s i : ℕ) :
    repeatWord w (s + i) = repeatWord w (s % p + i) := by
  unfold repeatWord
  congr 1
  apply Fin.ext
  change (s + i) % p = (s % p + i) % p
  rw [Nat.mod_add_mod]

private theorem repeatWord_add_period {n p : ℕ} [NeZero p]
    (w : Fin p → ZMod n) (s i : ℕ) :
    repeatWord w (s + p + i) = repeatWord w (s + i) := by
  rw [repeatWord_add w (s + p) i, repeatWord_add w s i, Nat.add_mod_right]

private theorem blockValue_mod_start {n p : ℕ} [NeZero p] (w : Fin p → ZMod n) (s l : ℕ) :
    blockValue (repeatWord w) s l = blockValue (repeatWord w) (s % p) l := by
  simp only [blockValue, blockSum, blockProd, repeatWord_add w s]

-- A period acts as the identity on block values once the block has at least b terms.
private theorem blockValue_add_period {n p : ℕ} [NeZero p] (w : Fin p → ZMod n)
    (b : ℕ) (hsum : ∀ i : Fin p, blockSum (repeatWord w) i p = 0)
    (hprod : ∀ i : Fin p,
      blockProd (repeatWord w) i p * blockProd (repeatWord w) i b =
        blockProd (repeatWord w) i b) (s l : ℕ) (hl : b ≤ l) :
    blockValue (repeatWord w) s (l + p) = blockValue (repeatWord w) s l := by
  -- Move the start to `i : Fin p`, where `hsum` and `hprod` apply directly.
  obtain ⟨i, hi⟩ : ∃ i : Fin p, (i : ℕ) = s % p := ⟨Fin.ofNat p s, Fin.val_ofNat p s⟩
  rw [blockValue_mod_start w s, blockValue_mod_start w s, ← hi, Nat.add_comm l p]
  simp only [blockValue, blockSum_add _ _ p l, blockProd_add _ _ p l, hsum i, zero_add]
  have hS : blockSum (repeatWord w) (i + p) l = blockSum (repeatWord w) i l := by
    simp only [blockSum, repeatWord_add_period]
  have hP : blockProd (repeatWord w) (i + p) l = blockProd (repeatWord w) i l := by
    simp only [blockProd, repeatWord_add_period]
  rw [hS, hP]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [blockProd_add, ← mul_assoc, hprod i]

private theorem reduce_block_length {n p b : ℕ} [NeZero p] (a : ℕ → ZMod n)
    (h : ∀ s l, b ≤ l → blockValue a s (l + p) = blockValue a s l) {s l : ℕ} (hl : b ≤ l) :
    blockValue a s l = blockValue a s ((l - b) % p + b) := by
  have aux (q r : ℕ) :
      blockValue a s (r + b + q * p) = blockValue a s (r + b) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, h s _ (by omega), ih]
  conv_lhs => rw [← Nat.sub_add_cancel hl, ← Nat.mod_add_div (l - b) p]
  simpa [Nat.mul_comm, Nat.add_right_comm] using aux ((l - b) / p) ((l - b) % p)

private theorem not_one_of_period {n p b : ℕ} [NeZero p] (w : Fin p → ZMod n)
    (hb : b ≤ 2) (hsum : ∀ i : Fin p, blockSum (repeatWord w) i p = 0)
    (hprod : ∀ i : Fin p,
      blockProd (repeatWord w) i p * blockProd (repeatWord w) i b =
        blockProd (repeatWord w) i b)
    (hne : ∀ i j : Fin p, blockValue (repeatWord w) i (j.val + b) ≠ 0) :
    ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod n)) := by
  apply not_one_of_word (repeatWord w)
  intro s l hl
  rw [reduce_block_length (repeatWord w) (blockValue_add_period w b hsum hprod)
    (hb.trans hl), blockValue_mod_start w]
  exact hne (Fin.ofNat p s) (Fin.ofNat p (l - b))

private theorem not_one_five : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 5)) := by
  apply not_one_of_period ![(2 : ZMod 5), 3] (b := 0) (by decide) <;> decide +kernel

private theorem not_one_seven : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 7)) := by
  apply not_one_of_period ![(2 : ZMod 7), 3, 3, 3, 3] (b := 0) (by decide) <;> decide +kernel

private theorem not_one_nine : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 9)) := by
  apply not_one_of_period ![(7 : ZMod 9), 4, 4, 7, 4, 4, 7, 4, 4] (b := 0) (by decide) <;>
    decide +kernel

private theorem not_one_twelve : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 12)) := by
  apply not_one_of_period ![(2 : ZMod 12), -2, 2, -2] (b := 2) (by decide) <;> decide +kernel

private theorem not_one_sixteen : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 16)) := by
  apply not_one_of_period ![(3 : ZMod 16), -3, 3, -3] (b := 0) (by decide) <;> decide +kernel

private def sixWord : Fin 4 → ZMod 6 := ![1, 3, 5, 3]

-- On this word, two adjacent blocks of the same length cannot both have value zero.
private theorem sixWord_no_adjacent_zeros (s l : ℕ) (hl : 2 ≤ l)
    (h0 : blockValue (repeatWord sixWord) s l = 0) :
    blockValue (repeatWord sixWord) (s + l) l ≠ 0 := by
  let a := repeatWord sixWord
  have hperiod := blockValue_add_period sixWord 2 (by decide +kernel) (by decide +kernel)
  have htable : ∀ i j : Fin 4,
      blockValue a i (j.val + 2) = 0 → blockValue a (i.val + j.val + 2) (j.val + 2) ≠ 0 := by
    decide +kernel
  intro h1
  let r := (l - 2) % 4 + 2
  have hr : l % 4 = r % 4 := by
    dsimp [r]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hl]
  rw [reduce_block_length a hperiod hl, blockValue_mod_start sixWord] at h0 h1
  have hstart : (s + l) % 4 = (s % 4 + r) % 4 := by
    rw [Nat.mod_add_mod]
    simp [Nat.add_mod, hr]
  have h1' : blockValue a (s % 4 + r) r = 0 := by
    rw [blockValue_mod_start sixWord, ← hstart]
    exact h1
  exact htable (Fin.ofNat 4 s) (Fin.ofNat 4 (l - 2)) h0 (by simpa [Nat.add_assoc] using h1')

/-- If `sumAddMulProdFamily c` over `ZMod 6` equals `blockValue` on every block of length at
least two of the repeated word `sixWord`, then it is not 2-vanishing. -/
private theorem not_two_of_sixWord {c : ZMod 6}
    (hc : ∀ s l, 2 ≤ l → sumAddMulProdFamily c l (fun i => repeatWord sixWord (s + i)) =
      blockValue (repeatWord sixWord) s l) :
    ¬ IsMVanishingFamily 2 (sumAddMulProdFamily c) := by
  intro h
  obtain ⟨l, hl, s, hs⟩ := h (repeatWord sixWord)
  exact sixWord_no_adjacent_zeros s l hl
    (by simpa only [zero_mul, add_zero, hc s l hl] using hs 0 (by decide))
    (by simpa only [one_mul, hc (s + l) l hl] using hs 1 (by decide))

private theorem not_two_six : ¬ IsMVanishingFamily 2 (sumAddMulProdFamily (1 : ZMod 6)) :=
  not_two_of_sixWord fun s l _ => family_eq_blockValue (repeatWord sixWord) s l

-- The first two entries of any block multiply to 3, and each later entry fixes 3.
private theorem sixWord_prod (s l : ℕ) (hl : 2 ≤ l) :
    blockProd (repeatWord sixWord) s l = 3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction t with
  | zero =>
    have h : ∀ i : Fin 4, blockProd (repeatWord sixWord) i 2 = 3 := by decide +kernel
    simpa only [Nat.add_zero, blockProd, Fin.val_ofNat, repeatWord_add sixWord s] using
      h (Fin.ofNat 4 s)
  | succ t ih =>
    change blockProd (repeatWord sixWord) s (2 + t + 1) = 3
    rw [blockProd_add, ih]
    have h : ∀ i : Fin 4, (3 : ZMod 6) * blockProd (repeatWord sixWord) i 1 = 3 := by
      decide +kernel
    simpa only [blockProd, Fin.val_ofNat, repeatWord_add sixWord (s + (2 + t))] using
      h (Fin.ofNat 4 (s + (2 + t)))

-- Only blocks of length at least two on this word are compared.
private theorem sixWord_neg_eq_blockValue (s l : ℕ) (hl : 2 ≤ l) :
    sumAddMulProdFamily (-1) l (fun i => repeatWord sixWord (s + i)) =
      blockValue (repeatWord sixWord) s l := by
  unfold sumAddMulProdFamily blockValue
  rw [Fin.sum_univ_eq_sum_range (fun i => repeatWord sixWord (s + i)),
    Fin.prod_univ_eq_prod_range (fun i => repeatWord sixWord (s + i))]
  change blockSum (repeatWord sixWord) s l + (-1 : ZMod 6) * blockProd (repeatWord sixWord) s l = _
  rw [sixWord_prod s l hl, show (-1 : ZMod 6) * 3 = 3 by decide]

-- The period (2, 1/2, -2, -1/2) has sum 0 and product 1.
-- Twice the block value for every remaining starting point and length is a small nonzero integer.
private theorem not_one_prime_gt_seven {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod p)) := by
  have hp8 : 8 < p := by
    by_contra! h
    have heq : p = 8 := by omega
    exact (by decide : ¬ Nat.Prime 8) (heq ▸ hp)
  have h2 : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun h => (Nat.not_le_of_gt (by omega)) (Nat.le_of_dvd (by decide : 0 < 2) h)
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 p).2 h2
  let y : ZMod p := ↑u⁻¹
  have hy : (2 : ZMod p) * y = 1 := by
    change (↑(2 : ℕ) : ZMod p) * y = 1
    rw [← hu]
    exact u.mul_inv
  let w : Fin 4 → ZMod p := ![2, y, -2, -y]
  apply not_one_of_period w (b := 0) (by decide)
  · intro i
    fin_cases i <;>
      norm_num [w, blockSum, Finset.sum_range_succ, repeatWord, Fin.ofNat]
  · intro i
    fin_cases i <;>
      norm_num [w, blockProd, Finset.prod_range_succ, repeatWord, Fin.ofNat] <;>
      linear_combination (2 * y + 1) * hy
  · let table : Fin 4 → Fin 4 → ℤ :=
      ![![2, 8, 7, -3], ![2, 2, -5, -3], ![2, -8, -3, 3], ![2, -2, 1, 3]]
    have htable (i j : Fin 4) :
        2 * blockValue (repeatWord w) i (j.val + 0) = (table i j : ZMod p) := by
      fin_cases i <;> fin_cases j <;>
        norm_num [w, table, blockValue, blockSum, blockProd, Finset.sum_range_succ,
          Finset.prod_range_succ, repeatWord, Fin.ofNat] <;> grind
    have hnz (k : ℕ) (hk : 0 < k) (hk' : k ≤ 8) : (k : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun h => (Nat.not_le_of_gt (hk'.trans_lt hp8)) (Nat.le_of_dvd hk h)
    intro i j h
    have heq := htable i j
    rw [h, mul_zero, eq_comm] at heq
    fin_cases i <;> fin_cases j <;> norm_num [table] at heq <;>
      first
      | exact hnz 1 (by decide) (by decide) (Nat.cast_one.trans heq)
      | exact hnz 2 (by decide) (by decide) heq
      | exact hnz 3 (by decide) (by decide) heq
      | exact hnz 5 (by decide) (by decide) heq
      | exact hnz 7 (by decide) (by decide) heq
      | exact hnz 8 (by decide) (by decide) heq

private theorem not_one_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod p)) := by
  by_cases h7 : 7 < p
  · exact not_one_prime_gt_seven hp h7
  have heq : p = 5 ∨ p = 7 := by
    have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have h6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
    omega
  rcases heq with rfl | rfl
  · exact not_one_five
  · exact not_one_seven

private theorem small_modulus (n : ℕ) :
    ¬ (9 ∣ n) → ¬ (12 ∣ n) → ¬ (16 ∣ n) →
      (∀ p, p.Prime → p ∣ n → p ≤ 3) →
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h9 h12 h16 hp
    have hn : n ≠ 0 := fun h => h9 (h ▸ dvd_zero 9)
    by_cases h1 : n = 1
    · exact Or.inl h1
    have hmin := Nat.minFac_prime h1
    have hd := Nat.minFac_dvd n
    have hle := hp _ hmin hd
    have hge := hmin.two_le
    obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      subst k
      rw [mul_zero] at hk
      exact hn hk
    have hklt : k < n := by
      rw [hk]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hmin.one_lt hkpos
    have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left _ _
    have hclass := ih k hklt (fun h => h9 (h.trans hkn)) (fun h => h12 (h.trans hkn))
      (fun h => h16 (h.trans hkn)) (fun q hq hqk => hp q hq (hqk.trans hkn))
    have hfac : n.minFac = 2 ∨ n.minFac = 3 := by omega
    rcases hclass with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hfac with h | h <;> rw [h] at hk <;> subst n <;>
      first
      | exact False.elim (h9 (by decide))
      | exact False.elim (h12 (by decide))
      | exact False.elim (h16 (by decide))
      | decide

private theorem not_one_other {n : ℕ} (hn : 1 < n)
    (h : n ∉ ({2, 3, 4, 6, 8} : Finset ℕ)) :
    ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod n)) := by
  by_cases h9 : 9 ∣ n
  · exact not_one_of_dvd h9 not_one_nine
  by_cases h12 : 12 ∣ n
  · exact not_one_of_dvd h12 not_one_twelve
  by_cases h16 : 16 ∣ n
  · exact not_one_of_dvd h16 not_one_sixteen
  by_cases hp : ∃ p, p.Prime ∧ p ∣ n ∧ 3 < p
  · obtain ⟨p, hprime, hd, h3⟩ := hp
    exact not_one_of_dvd hd (not_one_prime hprime h3)
  have hclass := small_modulus n h9 h12 h16
    (fun p hprime hd => Nat.le_of_not_gt (fun h3 => hp ⟨p, hprime, hd, h3⟩))
  rcases hclass with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  all_goals exact False.elim (h (by decide))

private theorem finite_progression (κ : Type) [Finite κ] [Nonempty κ] (m : ℕ) :
    ∃ N, ∀ c : ℕ → κ, ∃ s d, 0 < d ∧ s + m * d ≤ N ∧
      ∀ j ≤ m, c (s + j * d) = c s := by
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  obtain ⟨N, hN⟩ := vanDerWaerden (Fintype.card κ) (m + 1) Fintype.card_pos (by omega)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨s, d, hs, hd, hbound, hmono⟩ := hN (fun k => e (c k.val))
  simp only [Nat.add_sub_cancel] at hbound
  refine ⟨s, d, hd, hbound, fun j hj => e.injective (hmono j (by omega) (by omega) ?_ ?_)⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) s).trans hbound
  · exact ⟨hs, (Nat.le_add_right s (m * d)).trans hbound⟩

private theorem square_eq_one_blockProd {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ)
    (h : ∀ i < l, a (s + i) * a (s + i) = 1) :
    blockProd a s l * blockProd a s l = 1 := by
  unfold blockProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi => h i (Finset.mem_range.mp hi)

private theorem blockValue_drop_last {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ)
    (hsum : blockSum a s (l + 1) = 0) (hprod : blockProd a s (l + 1) = 1)
    (hlast : a (s + l) * a (s + l) = 1) : blockValue a s l = 0 := by
  have hS : blockSum a s l + a (s + l) = 0 := by
    simpa only [blockSum, Finset.sum_range_succ] using hsum
  have hP : blockProd a s l * a (s + l) = 1 := by
    simpa only [blockProd, Finset.prod_range_succ] using hprod
  have h : blockProd a s l = a (s + l) := by
    calc
      _ = (blockProd a s l * a (s + l)) * a (s + l) := by rw [mul_assoc, hlast, mul_one]
      _ = _ := by rw [hP, one_mul]
  simpa only [blockValue, h] using hS

-- Inside a window of self-inverse units, match both prefix values and the next m entries.
-- Shift successive blocks by offsets m, m-1, ... so that deleting the last entry of
-- each shifted block leaves consecutive blocks of the same length.
private theorem vanishing_of_unit_window {n m N : ℕ} (a : ℕ → ZMod n) (u : ℕ)
    (hN : ∀ c : ℕ → ZMod n × ZMod n × (Fin m → ZMod n), ∃ s d, 0 < d ∧ s + m * d ≤ N ∧
      ∀ j ≤ m, c (s + j * d) = c s)
    (hu : ∀ i < 3 * N + m, a (u + i) * a (u + i) = 1) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m, blockValue a (s + j * l) l = 0 := by
  let b (i : ℕ) := a (u + i)
  let c (k : ℕ) := (blockSum b 0 (3 * k), blockProd b 0 (3 * k), fun i : Fin m => b (3 * k + i))
  obtain ⟨s, d, hd, hbound, hmono⟩ := hN c
  let D := 3 * d
  let t (j : ℕ) := 3 * s + j * D
  have ht (j : ℕ) : t j = 3 * (s + j * d) := by dsimp [t, D]; ring
  have hD : 3 ≤ D := by dsimp [D]; omega
  refine ⟨D - 1, by omega, u + (3 * s + m), fun j hj => ?_⟩
  let r := m - j
  let k := t j + r
  have hend : t (j + 1) + r = k + D := by simp only [t, k, Nat.succ_mul]; omega
  have hstart : k = 3 * s + m + j * (D - 1) := by
    have h : j * (D - 1) + j = j * D := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    dsimp [k, t, r]
    omega
  have hk : k + D ≤ 3 * N + m := by
    rw [← hend, ht]
    have hj' : j + 1 ≤ m := by omega
    have h := (Nat.add_le_add_left (Nat.mul_le_mul_right d hj') s).trans hbound
    dsimp [r]
    omega
  have hcolor : c (s + j * d) = c (s + (j + 1) * d) :=
    (hmono j hj.le).trans (hmono (j + 1) hj).symm
  have hS : blockSum b 0 (t j) = blockSum b 0 (t (j + 1)) := by
    simpa only [ht, c] using congrArg Prod.fst hcolor
  have hP : blockProd b 0 (t j) = blockProd b 0 (t (j + 1)) := by
    simpa only [ht, c] using congrArg (fun x => x.2.1) hcolor
  have htail (i : ℕ) (hi : i < r) : b (t j + i) = b (t (j + 1) + i) := by
    let i' : Fin m := ⟨i, by dsimp [r] at hi; omega⟩
    simpa only [c, ht] using congrFun (congrArg (fun x => x.2.2) hcolor) i'
  have hsum : blockSum b k D = 0 := by
    have heq : blockSum b 0 k = blockSum b 0 (k + D) := by
      rw [← hend, show k = t j + r from rfl, blockSum_add b 0 (t j) r,
        blockSum_add b 0 (t (j + 1)) r, hS, zero_add, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun i hi => htail i (Finset.mem_range.mp hi)
    rw [blockSum_add b 0 k D, zero_add] at heq
    exact add_left_cancel (heq.symm.trans (add_zero _).symm)
  have hprod : blockProd b k D = 1 := by
    have heq : blockProd b 0 k = blockProd b 0 (k + D) := by
      rw [← hend, show k = t j + r from rfl, blockProd_add b 0 (t j) r,
        blockProd_add b 0 (t (j + 1)) r, hP, zero_add, zero_add]
      congr 1
      exact Finset.prod_congr rfl fun i hi => htail i (Finset.mem_range.mp hi)
    rw [blockProd_add b 0 k D, zero_add] at heq
    have hsq := square_eq_one_blockProd b 0 k (fun i hi => by
      simpa only [zero_add] using hu i (by omega))
    calc
      _ = blockProd b 0 k * (blockProd b 0 k * blockProd b k D) := by
        rw [← mul_assoc, hsq, one_mul]
      _ = 1 := by rw [← heq, hsq]
  have hz := blockValue_drop_last b k (D - 1)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)])
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)])
    (hu (k + (D - 1)) (by omega))
  simpa only [blockValue, blockSum, blockProd, b, hstart, Nat.add_assoc] using hz

-- Given a length after which all block products vanish, find consecutive blocks on
-- which both the sum and the product vanish.
private theorem zero_blocks_of_long_blockProd_eq_zero {n m W : ℕ} [NeZero n]
    (a : ℕ → ZMod n) (hprod : ∀ s l, W ≤ l → blockProd a s l = 0) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m,
      blockSum a (s + j * l) l = 0 ∧ blockProd a (s + j * l) l = 0 := by
  let L := W + 2
  obtain ⟨d, hd, s, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy
    (Finset.range (m + 1)) (fun k => blockSum a 0 (k * L))
  have hmono (j : ℕ) (hj : j ≤ m) : blockSum a 0 (s * L + j * (d * L)) = c := by
    simpa [nsmul_eq_mul, Nat.add_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.add_comm] using hc j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hL : L ≤ d * L := by simpa using Nat.mul_le_mul_right L (Nat.one_le_iff_ne_zero.mpr hd.ne')
  have hLtwo : 1 < L := by dsimp [L]; omega
  have hWL : W ≤ L := by dsimp [L]; omega
  refine ⟨d * L, hLtwo.trans_le hL, s * L, fun j hj => ?_⟩
  have hsum := hmono (j + 1) hj
  rw [Nat.succ_mul, ← Nat.add_assoc, blockSum_add, zero_add, hmono j hj.le] at hsum
  exact ⟨add_left_cancel (hsum.trans (add_zero _).symm), hprod _ _ (hWL.trans hL)⟩

-- If every short window contains a nonunit, a longer block contains three of them.
-- Their product is zero at each of the four vanishing moduli.
private theorem vanishing_of_nonunit_windows {n m W : ℕ} [NeZero n] (a : ℕ → ZMod n)
    (hw : ∀ s, ∃ i < W, a (s + i) * a (s + i) ≠ 1)
    (hmul : ∀ x y : ZMod n, x * x ≠ 1 → (x * y) * (x * y) ≠ 1)
    (hzero : ∀ x y z : ZMod n, x * x ≠ 1 → y * y ≠ 1 → z * z ≠ 1 → x * y * z = 0) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m, blockValue a (s + j * l) l = 0 := by
  have hbad (s : ℕ) : blockProd a s W * blockProd a s W ≠ 1 := by
    obtain ⟨i, hi, hne⟩ := hw s
    unfold blockProd
    rw [← Finset.mul_prod_erase (Finset.range W) (fun i => a (s + i)) (Finset.mem_range.mpr hi)]
    exact hmul _ _ hne
  have hlong (s l : ℕ) (hl : W + W + W ≤ l) : blockProd a s l = 0 := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [blockProd_add, blockProd_add _ _ (W + W) W, blockProd_add _ _ W W,
      hzero _ _ _ (hbad _) (hbad _) (hbad _), zero_mul]
  obtain ⟨l, hl, s, hs⟩ := zero_blocks_of_long_blockProd_eq_zero (m := m) a hlong
  refine ⟨l, hl, s, fun j hj => ?_⟩
  obtain ⟨hS, hP⟩ := hs j hj
  simp [blockValue, hS, hP]

private theorem vanishing_of_unit_arithmetic {n : ℕ} [NeZero n]
    (hmul : ∀ x y : ZMod n, x * x ≠ 1 → (x * y) * (x * y) ≠ 1)
    (hzero : ∀ x y z : ZMod n, x * x ≠ 1 → y * y ≠ 1 → z * z ≠ 1 → x * y * z = 0) :
    IsVanishingFamily (sumAddMulProdFamily (1 : ZMod n)) := by
  classical
  intro m _ a
  obtain ⟨N, hN⟩ := finite_progression (ZMod n × ZMod n × (Fin m → ZMod n)) m
  let W := 3 * N + m
  suffices h : ∃ l, 1 < l ∧ ∃ s, ∀ j < m, blockValue a (s + j * l) l = 0 by
    simpa only [family_eq_blockValue] using h
  by_cases hex : ∃ u, ∀ i < W, a (u + i) * a (u + i) = 1
  · obtain ⟨u, hu⟩ := hex
    exact vanishing_of_unit_window a u hN hu
  · push Not at hex
    exact vanishing_of_nonunit_windows a hex hmul hzero

-- Shift the j-th zero-sum, unit-product block right by j, then append its next entry.
-- The extra entry contributes the same value to the sum and to the product.
private theorem equal_blocks_of_unit_window {n m N : ℕ} (a : ℕ → ZMod n) (u : ℕ)
    (hN : ∀ c : ℕ → ZMod n × ZMod n × (Fin m → ZMod n), ∃ s d, 0 < d ∧ s + m * d ≤ N ∧
      ∀ j ≤ m, c (s + j * d) = c s)
    (hu : ∀ i < N + m, IsUnit (a (u + i))) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m, blockSum a (s + j * l) l = blockProd a (s + j * l) l := by
  let b (i : ℕ) := a (u + i)
  let colour (i : ℕ) := (blockSum b 0 i, blockProd b 0 i, fun j : Fin m => b (i + j))
  obtain ⟨s, d, hd, hbound, hmono⟩ := hN colour
  let t (j : ℕ) := s + j * d
  have hprefix (v : ℕ) (hv : v ≤ N + m) : IsUnit (blockProd b 0 v) := by
    induction v with
    | zero => simp [blockProd]
    | succ v ih =>
      rw [blockProd_add b 0 v 1]
      have hTerm : blockProd b v 1 = b v := by simp [blockProd]
      rw [zero_add, hTerm]
      exact (ih (by omega)).mul (hu v (by omega))
  refine ⟨d + 1, by omega, u + s, fun j hj => ?_⟩
  let v := t j + j
  have hNext : v + d = t (j + 1) + j := by
    simp only [v, t, Nat.add_mul, Nat.one_mul]
    omega
  have hStart : u + v = u + s + j * (d + 1) := by
    simp only [v, t, Nat.mul_add, Nat.mul_one]
    omega
  have hv : v ≤ N + m := by
    have ht : t j ≤ N := (Nat.add_le_add_left (Nat.mul_le_mul_right d hj.le) s).trans hbound
    dsimp [v]
    omega
  have hMatch : colour (t j) = colour (t (j + 1)) :=
    (hmono j hj.le).trans (hmono (j + 1) hj).symm
  have hS : blockSum b 0 (t j) = blockSum b 0 (t (j + 1)) :=
    congrArg Prod.fst hMatch
  have hP : blockProd b 0 (t j) = blockProd b 0 (t (j + 1)) :=
    congrArg (fun x => x.2.1) hMatch
  have hTail (i : ℕ) (hi : i ∈ Finset.range j) : b (t j + i) = b (t (j + 1) + i) :=
    congrFun (congrArg (fun x => x.2.2) hMatch) ⟨i, (Finset.mem_range.mp hi).trans hj⟩
  have hZero : blockSum b v d = 0 := by
    have hEq : blockSum b 0 v = blockSum b 0 (v + d) := by
      rw [hNext, show v = t j + j from rfl, blockSum_add b 0 (t j) j,
        blockSum_add b 0 (t (j + 1)) j, zero_add, zero_add, hS]
      congr 1
      exact Finset.sum_congr rfl hTail
    rw [blockSum_add b 0 v d, zero_add] at hEq
    exact add_left_cancel (hEq.symm.trans (add_zero _).symm)
  have hOne : blockProd b v d = 1 := by
    have hEq : blockProd b 0 v = blockProd b 0 (v + d) := by
      rw [hNext, show v = t j + j from rfl, blockProd_add b 0 (t j) j,
        blockProd_add b 0 (t (j + 1)) j, zero_add, zero_add, hP]
      congr 1
      exact Finset.prod_congr rfl hTail
    rw [blockProd_add b 0 v d, zero_add] at hEq
    exact (hprefix v hv).mul_left_cancel (hEq.symm.trans (mul_one _).symm)
  have hEqual : blockSum b v (d + 1) = blockProd b v (d + 1) := by
    rw [blockSum_add b v d 1, blockProd_add b v d 1, hZero, hOne, zero_add, one_mul] <;>
      simp [blockSum, blockProd]
  rw [← hStart]
  simpa only [blockSum, blockProd, b, Nat.add_assoc] using hEqual

private theorem prime_power_blockProd_eq_zero {p k W : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 0 < k) (a : ℕ → ZMod (p ^ k))
    (h : ∀ s, ∃ i < W, ¬ IsUnit (a (s + i))) (s l : ℕ) (hl : k * W ≤ l) :
    blockProd a s l = 0 := by
  have hDiv (s' : ℕ) : (p : ZMod (p ^ k)) ∣ blockProd a s' W := by
    obtain ⟨i, hi, hNonunit⟩ := h s'
    have hpVal : p ∣ (a (s' + i)).val := by
      by_contra hd
      exact hNonunit (by simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hd)
    obtain ⟨q, hq⟩ := hpVal
    have hFactor : (p : ZMod (p ^ k)) ∣ a (s' + i) := by
      refine ⟨(q : ZMod (p ^ k)), ?_⟩
      rw [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
    unfold blockProd
    rw [← Finset.mul_prod_erase (Finset.range W) (fun j => a (s' + j)) (Finset.mem_range.mpr hi)]
    exact hFactor.trans (dvd_mul_right _ _)
  have hPow (r : ℕ) : (p : ZMod (p ^ k)) ^ r ∣ blockProd a s (r * W) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, pow_succ, blockProd_add]
      exact dvd_mul_dvd ih (hDiv (s + r * W))
  have hpZero : (p : ZMod (p ^ k)) ^ k = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hZero : blockProd a s (k * W) = 0 := by
    obtain ⟨q, hq⟩ := hPow k
    simpa only [hpZero, zero_mul] using hq
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [blockProd_add, hZero, zero_mul]

end sumAddMulProd_one_classification

open sumAddMulProd_one_classification in
/-- **Classification of vanishing for the sum-plus-product family $F_1$.** Let $n > 1$ and let
$F_1$ be the family over $\mathbb{Z}/n$ given by
$F_1(b_1, \dots, b_l) = b_1 + \dots + b_l + b_1 \cdots b_l$. If $n \notin \{2, 3, 4, 6, 8\}$,
then $F_1$ is not $m$-vanishing for any $m > 0$. If $n \in \{2, 3, 4, 8\}$, then $F_1$ is
vanishing. If $n = 6$, then $F_1$ is $1$-vanishing but not $m$-vanishing for any $m > 1$.

Source: Arie Bialostocki and Vladyslav Oles, *On Generalizing the Van Der Waerden Theorem
to Some Symmetric Functions*, INTEGERS 26 (2026), Article A25, Theorem 3
(`integers-2026-A25-thm-3`). -/
public theorem sumAddMulProd_one_classification {n : ℕ} (hn : 1 < n) :
    (n ∉ ({2, 3, 4, 6, 8} : Finset ℕ) →
      ∀ m, 0 < m → ¬ IsMVanishingFamily m (sumAddMulProdFamily (1 : ZMod n))) ∧
    (n ∈ ({2, 3, 4, 8} : Finset ℕ) → IsVanishingFamily (sumAddMulProdFamily (1 : ZMod n))) ∧
    (n = 6 → IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod n)) ∧
      ∀ m, 1 < m → ¬ IsMVanishingFamily m (sumAddMulProdFamily (1 : ZMod n))) := by
  refine ⟨fun h m hm hmvanish => not_one_other hn h (hmvanish.mono hm), ?_, ?_⟩
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      exact vanishing_of_unit_arithmetic (by decide +kernel) (by decide +kernel)
  · rintro rfl
    exact ⟨isMVanishingFamily_one_sumAddMulProd_one_six,
      fun m hm h => not_two_six (h.mono hm)⟩

open sumAddMulProd_one_classification in
/-- **$F_{\pm 1}$ over $\mathbb{Z}/6$ is not $m$-vanishing for $m > 1$.** For every $m > 1$,
neither of the sum-plus-product families $F_{-1}$ and $F_1$ over $\mathbb{Z}/6$, where
$F_c(b_1, \dots, b_l) = b_1 + \dots + b_l + c\, b_1 \cdots b_l$, is $m$-vanishing.

Source: Arie Bialostocki and Vladyslav Oles, *On Generalizing the Van Der Waerden Theorem
to Some Symmetric Functions*, INTEGERS 26 (2026), Article A25, Lemma 4
(`integers-2026-A25-lem-4`). -/
public theorem not_isMVanishingFamily_sumAddMulProd_six {m : ℕ} (hm : 1 < m) :
    ¬ IsMVanishingFamily m (sumAddMulProdFamily (-1 : ZMod 6)) ∧
      ¬ IsMVanishingFamily m (sumAddMulProdFamily (1 : ZMod 6)) := by
  refine ⟨?_, ((sumAddMulProd_one_classification (n := 6) (by decide)).2.2 rfl).2 m hm⟩
  exact fun h => not_two_of_sixWord sixWord_neg_eq_blockValue (h.mono (show 2 ≤ m from hm))

open sumAddMulProd_one_classification in
/-- **The sum-minus-product family is vanishing modulo prime powers.** Let $p$ be a prime,
$k > 0$ and $n = p^k$, and let $F_{-1}$ be the family over $\mathbb{Z}/n\mathbb{Z}$ sending a
block $(b_1, \dots, b_l)$ to $\sum_i b_i - \prod_i b_i$. Then $F_{-1}$ is vanishing.

Source: Arie Bialostocki and Vladyslav Oles, *On Generalizing the Van Der Waerden Theorem
to Some Symmetric Functions*, INTEGERS 26 (2026), Article A25, Theorem 4
(`integers-2026-A25-thm-4`). -/
public theorem isVanishingFamily_sumAddMulProd_neg_one_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    IsVanishingFamily (sumAddMulProdFamily (-1 : ZMod (p ^ k))) := by
  classical
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro m _ a
  suffices ∃ l, 1 < l ∧ ∃ s, ∀ j < m,
      blockSum a (s + j * l) l = blockProd a (s + j * l) l by
    obtain ⟨l, hl, s, h⟩ := this
    refine ⟨l, hl, s, fun j hj => ?_⟩
    rw [sumAddMulProdFamily, neg_one_mul, ← sub_eq_add_neg,
      Fin.sum_univ_eq_sum_range (fun i => a (s + j * l + i)),
      Fin.prod_univ_eq_prod_range (fun i => a (s + j * l + i))]
    exact sub_eq_zero.mpr (h j hj)
  let R := ZMod (p ^ k)
  obtain ⟨N, hN⟩ := finite_progression (R × R × (Fin m → R)) m
  by_cases hWindow : ∃ u, ∀ i < N + m, IsUnit (a (u + i))
  · obtain ⟨u, hu⟩ := hWindow
    exact equal_blocks_of_unit_window a u hN hu
  · push Not at hWindow
    obtain ⟨l, hl, s, hs⟩ := zero_blocks_of_long_blockProd_eq_zero (m := m) a
      (prime_power_blockProd_eq_zero hp hk a hWindow)
    exact ⟨l, hl, s, fun j hj => (hs j hj).1.trans (hs j hj).2.symm⟩

end MetaMathlibExt
