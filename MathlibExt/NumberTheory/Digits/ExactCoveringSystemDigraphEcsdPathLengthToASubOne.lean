/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.NegTwoCubeDvd

/-!
# Shortest walks to `±(a - 1)` in `G(-2n + 1, -2n + a)`

For `m ≥ 1` and `a = 1 + 3 ^ m` or `a = 1 - 3 ^ m`, the least `k` with `a - 1` a
`k`-descendant of `0` in `G(-2n + 1, -2n + a)` is `3 ^ m`, and likewise for `-(a - 1)`.
The lower bound is the order of `-2` modulo `3 ^ (m + 1)` via the lifting-the-exponent
lemma `Int.emultiplicity_pow_sub_pow`; the upper bound is an explicit walk from negabinary
range bounds with lifting for `1 - (-2) ^ (3 ^ m)`.

Statements from Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

private theorem three_pow_ge_three (m : ℕ) (hm : 1 ≤ m) : 3 ≤ 3 ^ m := by
  calc (3 : ℕ) = 3 ^ 1 := by simp
    _ ≤ 3 ^ m := by gcongr

private theorem three_pow_odd (m : ℕ) : Odd (3 ^ m : ℕ) := (by decide : Odd (3 : ℕ)).pow

private theorem neg_two_order_dvd (m k : ℕ) (_hk_ne : k ≠ 0)
    (h : (3 : ℤ) ^ (m + 1) ∣ 1 - (-2) ^ k) : 3 ^ m ∣ k := by
  have h3 : ((3 : ℕ) : ℤ) = 3 := by norm_cast
  have hLTE := Int.emultiplicity_pow_sub_pow (p := 3) Nat.prime_three (by decide)
    (x := 1) (y := -2) (by decide) (by decide) k
  have he0 : emultiplicity (((3 : ℕ)) : ℤ) ((1 : ℤ) - (-2)) = 1 := by
    have hval : (1 : ℤ) - (-2) = ((3 : ℕ) : ℤ) := by decide
    rw [hval]
    apply FiniteMultiplicity.emultiplicity_self
    rw [Int.finiteMultiplicity_iff]
    constructor <;> decide
  have h' : (((3 : ℕ)) : ℤ) ^ (m + 1) ∣ (1 : ℤ) ^ k - (-2) ^ k := by
    rw [h3]
    simpa using h
  have h1 := (pow_dvd_iff_le_emultiplicity).mp h'
  rw [hLTE, he0] at h1
  have h2 : ((m : ℕ) : ℕ∞) ≤ emultiplicity 3 k := by
    have h1' : ((m : ℕ) : ℕ∞) + 1 ≤ emultiplicity 3 k + 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using h1
    exact (WithTop.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp h1'
  exact (pow_dvd_iff_le_emultiplicity).mpr h2

private theorem neg_two_order_le (m k : ℕ) (hk_ne : k ≠ 0)
    (h : (3 : ℤ) ^ (m + 1) ∣ 1 - (-2) ^ k) : 3 ^ m ≤ k := by
  have hdvd := neg_two_order_dvd m k hk_ne h
  have hpos : 0 < k := Nat.pos_of_ne_zero hk_ne
  exact Nat.le_of_dvd hpos hdvd

private theorem neg_two_pow_dvd (m : ℕ) : (3 : ℤ) ^ (m + 1) ∣ 1 - (-2) ^ (3 ^ m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h3 : (3 : ℤ) * (3 : ℤ) ^ m = (3 : ℤ) ^ (m + 1) := by ring
    have h9 : (9 : ℤ) * (3 : ℤ) ^ m = (3 : ℤ) ^ (m + 1 + 1) := by ring
    have h3k : 3 * 3 ^ m = 3 ^ (m + 1) := by
      have : (3 : ℕ) ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
      omega
    have hcube := three_mul_dvd_one_sub_neg_two_pow_cube ((3 : ℤ) ^ m) (3 ^ m) (by
      rw [h3]
      exact ih)
    rw [h9, h3k] at hcube
    exact hcube

private theorem obtain_Q (m : ℕ) :
    ∃ Q : ℤ, 3 * (((3 ^ m : ℕ)) : ℤ) * Q = 1 + (2 : ℤ) ^ (3 ^ m) := by
  have hNodd : Odd (3 ^ m : ℕ) := three_pow_odd m
  have hneg : (-2 : ℤ) ^ (3 ^ m) = -((2 : ℤ) ^ (3 ^ m)) := hNodd.neg_pow (2 : ℤ)
  have hdiv := neg_two_pow_dvd m
  rw [hneg, sub_neg_eq_add] at hdiv
  have hNcast : (((3 ^ m : ℕ)) : ℤ) = (3 : ℤ) ^ m := by norm_cast
  have hpow : (3 : ℤ) ^ (m + 1) = 3 * (((3 ^ m : ℕ)) : ℤ) := by
    rw [hNcast]
    ring
  rw [hpow] at hdiv
  obtain ⟨Q, hQ⟩ := hdiv
  exact ⟨Q, hQ.symm⟩

private theorem walk_congr (m : ℕ) (a : ℤ) (N : ℕ) (hN : (N : ℤ) = 3 ^ m)
    (ha : a = 1 + 3 ^ m ∨ a = 1 - 3 ^ m)
    (k : ℕ) (n : ℤ) (h : IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) k 0 n) :
    (3 * (N : ℤ)) ∣ (3 * n - (1 - (-2) ^ k)) := by
  induction k generalizing n with
  | zero =>
    simp only [IsKDescendant] at h
    subst h
    simp
  | succ k ih =>
    obtain ⟨x, hxk, hxn⟩ := h
    have hdiv := ih x hxk
    rw [ecsdAdj_two] at hxn
    have hpow : (-2 : ℤ) ^ (k + 1) = -2 * (-2) ^ k := by ring
    have ha3 : 3 * a = 3 + 3 * ((a - 1 : ℤ)) := by ring
    have hdvd : (3 * (N : ℤ)) ∣ 3 * (a - 1) := by
      rcases ha with ha | ha
      · have h1 : (a - 1 : ℤ) = 3 ^ m := by rw [ha]; ring
        rw [h1, ← hN]
      · have h1 : (a - 1 : ℤ) = -(3 ^ m : ℤ) := by rw [ha]; ring
        rw [h1, ← hN]
        exact ⟨-1, by ring⟩
    obtain ⟨t, ht⟩ := hdiv
    rcases hxn with hxn | hxn
    · subst hxn
      refine ⟨-2 * t, ?_⟩
      rw [hpow]
      linarith [ht]
    · subst hxn
      obtain ⟨s, hs⟩ := hdvd
      refine ⟨-2 * t + s, ?_⟩
      rw [hpow]
      linarith [ht, hs, ha3]

private theorem lower_bound (m : ℕ) (a : ℤ) (ha : a = 1 + 3 ^ m ∨ a = 1 - 3 ^ m)
    (T : ℤ) (hT : T = (3 ^ m : ℕ) ∨ T = -((3 ^ m : ℕ) : ℤ))
    (k : ℕ) (h : IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) k 0 T) :
    3 ^ m ≤ k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [IsKDescendant] at h
    have hNpos : (0 : ℤ) < ((3 ^ m : ℕ) : ℤ) := by positivity
    rcases hT with rfl | rfl <;> omega
  · have hNcast : (((3 ^ m : ℕ)) : ℤ) = (3 : ℤ) ^ m := by norm_cast
    have hcong := walk_congr m a (3 ^ m) hNcast ha k T h
    have h3T : (3 * (((3 ^ m : ℕ)) : ℤ)) ∣ 3 * T := by
      rcases hT with rfl | rfl
      · exact dvd_refl _
      · exact ⟨-1, by ring⟩
    have hdiv0 := dvd_sub h3T hcong
    have hdiv : (3 * (((3 ^ m : ℕ)) : ℤ)) ∣ 1 - (-2) ^ k := by
      have heq : 3 * T - (3 * T - (1 - (-2) ^ k)) = 1 - (-2) ^ k := by ring
      simpa [heq] using hdiv0
    have hpow : (3 : ℤ) ^ (m + 1) = 3 * (((3 ^ m : ℕ)) : ℤ) := by
      rw [hNcast]
      ring
    rw [← hpow] at hdiv
    exact neg_two_order_le m k hk0 hdiv

private def minMax : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 => (-2 * (minMax n).2, 1 - 2 * (minMax n).1)

private def minNeg (n : ℕ) : ℤ := (minMax n).1

private def maxNeg (n : ℕ) : ℤ := (minMax n).2

private theorem min_succ (n : ℕ) : minNeg (n + 1) = -2 * maxNeg n := rfl

private theorem max_succ (n : ℕ) : maxNeg (n + 1) = 1 - 2 * minNeg n := rfl

private theorem step_bits (N : ℕ) (S : ℤ) (hlo : minNeg (N + 1) ≤ S)
    (hhi : S ≤ maxNeg (N + 1)) :
    ∃ b0 T : ℤ, (b0 = 0 ∨ b0 = 1) ∧ S = b0 - 2 * T ∧
      minNeg N ≤ T ∧ T ≤ maxNeg N := by
  set b0 := S % 2 with hb0
  have hb0_nonneg : 0 ≤ b0 := Int.emod_nonneg S (by decide)
  have hb0_lt : b0 < 2 := Int.emod_lt_of_pos S (by decide)
  have hb0_cases : b0 = 0 ∨ b0 = 1 := by omega
  have hdiv := Int.mul_ediv_add_emod S 2
  have hS : S = b0 + 2 * (S / 2) := by omega
  refine ⟨b0, -(S / 2), hb0_cases, by linarith, ?_, ?_⟩
  · rw [min_succ] at hlo
    rw [max_succ] at hhi
    omega
  · rw [min_succ] at hlo
    rw [max_succ] at hhi
    omega

private theorem min_max_formulas : ∀ n : ℕ,
    (Even n → 3 * minNeg n = 2 - 2 ^ (n + 1) ∧ 3 * maxNeg n = 2 ^ n - 1) ∧
    (Odd n → 3 * minNeg n = 2 - 2 ^ n ∧ 3 * maxNeg n = 2 ^ (n + 1) - 1) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro _
      constructor <;> simp [minNeg, maxNeg, minMax]
    · intro h
      exact absurd h (by decide)
  | succ n ih =>
    obtain ⟨ih_even, ih_odd⟩ := ih
    constructor
    · intro heven
      have hodd : Odd n := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have ⟨hmin, hmax⟩ := ih_odd hodd
      have hpow1 : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
      constructor
      · rw [min_succ]
        have h1 : (3 : ℤ) * (-2 * maxNeg n) = -2 * (3 * maxNeg n) := by ring
        rw [h1, hmax, hpow1]
        ring
      · rw [max_succ]
        have h1 : (3 : ℤ) * (1 - 2 * minNeg n) = 3 - 2 * (3 * minNeg n) := by ring
        rw [h1, hmin]
        ring
    · intro hodd
      have heven : Even n := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have ⟨hmin, hmax⟩ := ih_even heven
      have hpow2 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
      constructor
      · rw [min_succ]
        have h1 : (3 : ℤ) * (-2 * maxNeg n) = -2 * (3 * maxNeg n) := by ring
        rw [h1, hmax]
        ring
      · rw [max_succ]
        have h1 : (3 : ℤ) * (1 - 2 * minNeg n) = 3 - 2 * (3 * minNeg n) := by ring
        rw [h1, hmin, hpow2]
        ring

private theorem walk_exists (d : ℤ) : ∀ (N : ℕ) (S : ℤ), minNeg N ≤ S → S ≤ maxNeg N →
    ∃ n : ℤ, 3 * n = 1 - (-2) ^ N + 3 * d * S ∧
      IsKDescendant (ecsdAdj ![-2, -2] ![1, 1 + d]) N 0 n := by
  intro N
  induction N with
  | zero =>
    intro S hlo hhi
    have hS : S = 0 := le_antisymm hhi hlo
    subst hS
    refine ⟨0, by simp, rfl⟩
  | succ N ih =>
    intro S hlo hhi
    obtain ⟨b0, T, hb0, hST, hTlo, hThi⟩ := step_bits N S hlo hhi
    obtain ⟨nT, hnT, hwT⟩ := ih T hTlo hThi
    have hpow : (-2 : ℤ) ^ (N + 1) = -2 * (-2) ^ N := by ring
    refine ⟨-2 * nT + 1 + b0 * d, ?_, ?_⟩
    · linear_combination -2 * hnT - 3 * d * hST + hpow
    · refine ⟨nT, hwT, ?_⟩
      rw [ecsdAdj_two]
      rcases hb0 with rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)

private theorem pow2_succ_ge : ∀ N : ℕ, 3 ≤ N → 5 * N + 1 ≤ 2 ^ (N + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : (2 : ℕ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    have h2 : 2 * (5 * n + 1) ≤ 2 * 2 ^ (n + 1) := by gcongr
    have h3 : 5 * (n + 1) + 1 ≤ 2 * (5 * n + 1) := by omega
    rw [hpow]
    omega

private theorem S1_mem (N : ℕ) (Q : ℤ) (hN3 : 3 ≤ N) (hNodd : Odd N)
    (hQ : 3 * (N : ℤ) * Q = 1 + (2 : ℤ) ^ N) :
    minNeg N ≤ 1 - Q ∧ 1 - Q ≤ maxNeg N := by
  have hform := (min_max_formulas N).2 hNodd
  obtain ⟨hmin, hmax⟩ := hform
  have hpow : (2 : ℤ) ^ (N + 1) = 2 * (2 : ℤ) ^ N := by ring
  rw [hpow] at hmax
  have hNpos : (0 : ℤ) < (N : ℤ) := by norm_cast; omega
  have hPnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ N := by positivity
  have h3NQpos : (0 : ℤ) < 3 * (N : ℤ) * Q := by
    rw [hQ]
    linarith
  have h3Npos : (0 : ℤ) < 3 * (N : ℤ) := by nlinarith
  have hQpos : (0 : ℤ) < Q := pos_of_mul_pos_right h3NQpos h3Npos.le
  have hQge1 : (1 : ℤ) ≤ Q := by omega
  have hPge1 : (1 : ℤ) ≤ (2 : ℤ) ^ N := one_le_pow₀ (by decide)
  have hN1 : (1 : ℤ) ≤ (N : ℤ) := by norm_cast; omega
  have hfact := mul_nonneg (sub_nonneg.mpr hN1) (add_nonneg hPnonneg zero_le_one)
  constructor
  · nlinarith [hmin, hQ, hNpos, hPnonneg, hfact]
  · nlinarith [hmax, hQge1, hPge1]

private theorem S2_mem (N : ℕ) (Q : ℤ) (hN3 : 3 ≤ N) (hNodd : Odd N)
    (hQ : 3 * (N : ℤ) * Q = 1 + (2 : ℤ) ^ N) :
    minNeg N ≤ -1 - Q ∧ -1 - Q ≤ maxNeg N := by
  have hform := (min_max_formulas N).2 hNodd
  obtain ⟨hmin, hmax⟩ := hform
  have hpow : (2 : ℤ) ^ (N + 1) = 2 * (2 : ℤ) ^ N := by ring
  rw [hpow] at hmax
  have hNpos : (0 : ℤ) < (N : ℤ) := by norm_cast; omega
  have hPnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ N := by positivity
  have h3NQpos : (0 : ℤ) < 3 * (N : ℤ) * Q := by
    rw [hQ]
    linarith
  have h3Npos : (0 : ℤ) < 3 * (N : ℤ) := by nlinarith
  have hQpos : (0 : ℤ) < Q := pos_of_mul_pos_right h3NQpos h3Npos.le
  have hQge1 : (1 : ℤ) ≤ Q := by omega
  have hPge1 : (1 : ℤ) ≤ (2 : ℤ) ^ N := one_le_pow₀ (by decide)
  have hpow2' : 5 * (N : ℤ) + 1 ≤ 2 * (2 : ℤ) ^ N := by
    have h := pow2_succ_ge N hN3
    have h2 : ((5 * N + 1 : ℕ) : ℤ) ≤ ((2 ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h2
    have h3 : (2 : ℤ) ^ (N + 1) = 2 * (2 : ℤ) ^ N := by ring
    rw [h3] at h2
    linarith
  have hN3' : (3 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN3
  constructor
  · nlinarith [hmin, hQ, hNpos, hPnonneg, hpow2',
      mul_nonneg (sub_nonneg.mpr hN3') hPnonneg]
  · nlinarith [hmax, hQge1, hPge1]

private theorem S3_mem (N : ℕ) (Q : ℤ) (hN3 : 3 ≤ N) (hNodd : Odd N)
    (hQ : 3 * (N : ℤ) * Q = 1 + (2 : ℤ) ^ N) :
    minNeg N ≤ Q - 1 ∧ Q - 1 ≤ maxNeg N := by
  have hform := (min_max_formulas N).2 hNodd
  obtain ⟨hmin, hmax⟩ := hform
  have hpow : (2 : ℤ) ^ (N + 1) = 2 * (2 : ℤ) ^ N := by ring
  rw [hpow] at hmax
  have hNpos : (0 : ℤ) < (N : ℤ) := by norm_cast; omega
  have hPnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ N := by positivity
  have h3NQpos : (0 : ℤ) < 3 * (N : ℤ) * Q := by
    rw [hQ]
    linarith
  have h3Npos : (0 : ℤ) < 3 * (N : ℤ) := by nlinarith
  have hQpos : (0 : ℤ) < Q := pos_of_mul_pos_right h3NQpos h3Npos.le
  have hQge1 : (1 : ℤ) ≤ Q := by omega
  have hPge2 : (2 : ℤ) ≤ (2 : ℤ) ^ N := by
    have h1N : (1 : ℕ) ≤ N := by omega
    have hle : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ N := pow_le_pow_right₀ (by decide) h1N
    simpa using hle
  have hN3' : (3 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN3
  have h2N1 : (1 : ℤ) ≤ 2 * (N : ℤ) - 1 := by linarith
  constructor
  · nlinarith [hmin, hQge1, hPge2]
  · nlinarith [hmax, hQ, hNpos, hPnonneg,
      mul_nonneg (add_nonneg hPnonneg zero_le_one) (sub_nonneg.mpr h2N1)]

private theorem S4_mem (N : ℕ) (Q : ℤ) (hN3 : 3 ≤ N) (hNodd : Odd N)
    (hQ : 3 * (N : ℤ) * Q = 1 + (2 : ℤ) ^ N) :
    minNeg N ≤ Q + 1 ∧ Q + 1 ≤ maxNeg N := by
  have hform := (min_max_formulas N).2 hNodd
  obtain ⟨hmin, hmax⟩ := hform
  have hpow : (2 : ℤ) ^ (N + 1) = 2 * (2 : ℤ) ^ N := by ring
  rw [hpow] at hmax
  have hNpos : (0 : ℤ) < (N : ℤ) := by norm_cast; omega
  have hPnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ N := by positivity
  have h3NQpos : (0 : ℤ) < 3 * (N : ℤ) * Q := by
    rw [hQ]
    linarith
  have h3Npos : (0 : ℤ) < 3 * (N : ℤ) := by nlinarith
  have hQpos : (0 : ℤ) < Q := pos_of_mul_pos_right h3NQpos h3Npos.le
  have hQge1 : (1 : ℤ) ≤ Q := by omega
  have hPge2 : (2 : ℤ) ≤ (2 : ℤ) ^ N := by
    have h1N : (1 : ℕ) ≤ N := by omega
    have hle : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ N := pow_le_pow_right₀ (by decide) h1N
    simpa using hle
  have hPgeSucc : (N : ℤ) + 1 ≤ (2 : ℤ) ^ N := by
    have h : N + 1 ≤ 2 ^ N := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact_mod_cast h
  have hN3' : (3 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN3
  have h2N1 : (0 : ℤ) ≤ 2 * (N : ℤ) - 1 := by linarith
  have hN2 : (2 : ℤ) ≤ (N : ℤ) := by linarith
  have h2N0 : (0 : ℤ) ≤ 2 * (N : ℤ) := by linarith
  constructor
  · nlinarith [hmin, hQge1, hPge2]
  · nlinarith [hmax, hQ, hNpos, hPnonneg, hPgeSucc,
      mul_nonneg (sub_nonneg.mpr hPgeSucc) (sub_nonneg.mpr h2N1),
      mul_nonneg (sub_nonneg.mpr hN2) (add_nonneg h2N0 zero_le_one)]

@[expose] public section

/-- **Shortest walks to $\pm(a - 1)$ in $G(-2n + 1, -2n + a)$.** Let $m \ge 1$ be an integer and
$a = 1 + 3^m$ or $a = 1 - 3^m$. Then in $G(-2n + 1, -2n + a)$ the least $k \in \mathbb{N}$ such
that $a - 1$ is a $k$-descendant of $0$ (the end of a directed walk of exactly $k$ edges from
$0$) is $3^m$, and the least $k$ such that $-(a - 1)$ is a $k$-descendant of $0$ is also $3^m$.

The paper states this for every $a \notin \{0, 2\}$, which is false: for $a = 6$ the shortest
walk from $0$ to $5$ has $4$ edges. Its proof uses that the cycle through $0$ has $|a - 1|$
edges, which holds when the digraph has a single component.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 16
(`integers-2026-A107-thm-16`). -/
public theorem ecsd_path_length_to_a_sub_one (m : ℕ) (hm : 1 ≤ m) (a : ℤ)
    (ha : a = 1 + 3 ^ m ∨ a = 1 - 3 ^ m) :
    IsLeast {k : ℕ | IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) k 0 (a - 1)} (3 ^ m) ∧
      IsLeast {k : ℕ | IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) k 0 (-(a - 1))} (3 ^ m) := by
  have hN3 : 3 ≤ 3 ^ m := three_pow_ge_three m hm
  have hNodd : Odd (3 ^ m : ℕ) := three_pow_odd m
  have hNcast : (((3 ^ m : ℕ)) : ℤ) = (3 : ℤ) ^ m := by norm_cast
  have hP1 : (1 : ℤ) - (-2) ^ (3 ^ m) = 1 + (2 : ℤ) ^ (3 ^ m) := by
    have hneg : (-2 : ℤ) ^ (3 ^ m) = -((2 : ℤ) ^ (3 ^ m)) := hNodd.neg_pow (2 : ℤ)
    rw [hneg, sub_neg_eq_add]
  obtain ⟨Q, hQ⟩ := obtain_Q m
  rcases ha with ha | ha
  · have hd : a - 1 = (((3 ^ m : ℕ)) : ℤ) := by
      rw [ha, hNcast]
      ring
    have ha_eq : a = 1 + (((3 ^ m : ℕ)) : ℤ) := by
      rw [ha, ← hNcast]
    have hda : (1 : ℤ) + (((3 ^ m : ℕ)) : ℤ) = a := ha_eq.symm
    have hmem1 : IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) (3 ^ m) 0 (a - 1) := by
      rw [hd]
      obtain ⟨hSlo, hShi⟩ := S1_mem (3 ^ m) Q hN3 hNodd hQ
      obtain ⟨n, hn, hw⟩ := walk_exists (((3 ^ m : ℕ)) : ℤ) (3 ^ m) (1 - Q) hSlo hShi
      rw [hda] at hw
      have h3n : 3 * n = 3 * (((3 ^ m : ℕ)) : ℤ) := by
        linear_combination hn - hQ + hP1
      have hnN : n = (((3 ^ m : ℕ)) : ℤ) := by omega
      rw [hnN] at hw
      exact hw
    have hmem2 : IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) (3 ^ m) 0 (-(a - 1)) := by
      rw [hd]
      obtain ⟨hSlo, hShi⟩ := S2_mem (3 ^ m) Q hN3 hNodd hQ
      obtain ⟨n, hn, hw⟩ := walk_exists (((3 ^ m : ℕ)) : ℤ) (3 ^ m) (-1 - Q) hSlo hShi
      rw [hda] at hw
      have h3n : 3 * n = 3 * (-(((3 ^ m : ℕ)) : ℤ)) := by
        linear_combination hn - hQ + hP1
      have hnN : n = -(((3 ^ m : ℕ)) : ℤ) := by omega
      rw [hnN] at hw
      exact hw
    have hT1 : a - 1 = (((3 ^ m : ℕ)) : ℤ) ∨ a - 1 = -(((3 ^ m : ℕ)) : ℤ) := Or.inl hd
    have hT2 : -(a - 1) = (((3 ^ m : ℕ)) : ℤ) ∨ -(a - 1) = -(((3 ^ m : ℕ)) : ℤ) := by
      rw [hd]
      exact Or.inr rfl
    refine ⟨⟨hmem1, fun k hk => lower_bound m a (Or.inl ha) (a - 1) hT1 k hk⟩,
      ⟨hmem2, fun k hk => lower_bound m a (Or.inl ha) (-(a - 1)) hT2 k hk⟩⟩
  · have hd : a - 1 = -(((3 ^ m : ℕ)) : ℤ) := by
      rw [ha, hNcast]
      ring
    have ha_eq : a = 1 - (((3 ^ m : ℕ)) : ℤ) := by
      rw [ha, ← hNcast]
    have hda : (1 : ℤ) + (-(((3 ^ m : ℕ)) : ℤ)) = a := by
      rw [ha_eq]
      ring
    have hmem1 : IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) (3 ^ m) 0 (a - 1) := by
      rw [hd]
      obtain ⟨hSlo, hShi⟩ := S4_mem (3 ^ m) Q hN3 hNodd hQ
      obtain ⟨n, hn, hw⟩ := walk_exists (-(((3 ^ m : ℕ)) : ℤ)) (3 ^ m) (Q + 1) hSlo hShi
      rw [hda] at hw
      have h3n : 3 * n = 3 * (-(((3 ^ m : ℕ)) : ℤ)) := by
        linear_combination hn - hQ + hP1
      have hnN : n = -(((3 ^ m : ℕ)) : ℤ) := by omega
      rw [hnN] at hw
      exact hw
    have hmem2 : IsKDescendant (ecsdAdj ![-2, -2] ![1, a]) (3 ^ m) 0 (-(a - 1)) := by
      have hneg : -(a - 1) = (((3 ^ m : ℕ)) : ℤ) := by
        rw [hd]
        ring
      rw [hneg]
      obtain ⟨hSlo, hShi⟩ := S3_mem (3 ^ m) Q hN3 hNodd hQ
      obtain ⟨n, hn, hw⟩ := walk_exists (-(((3 ^ m : ℕ)) : ℤ)) (3 ^ m) (Q - 1) hSlo hShi
      rw [hda] at hw
      have h3n : 3 * n = 3 * (((3 ^ m : ℕ)) : ℤ) := by
        linear_combination hn - hQ + hP1
      have hnN : n = (((3 ^ m : ℕ)) : ℤ) := by omega
      rw [hnN] at hw
      exact hw
    have hT1 : a - 1 = (((3 ^ m : ℕ)) : ℤ) ∨ a - 1 = -(((3 ^ m : ℕ)) : ℤ) := Or.inr hd
    have hT2 : -(a - 1) = (((3 ^ m : ℕ)) : ℤ) ∨ -(a - 1) = -(((3 ^ m : ℕ)) : ℤ) := by
      have hneg : -(a - 1) = (((3 ^ m : ℕ)) : ℤ) := by
        rw [hd]
        ring
      exact Or.inl hneg
    refine ⟨⟨hmem1, fun k hk => lower_bound m a (Or.inr ha) (a - 1) hT1 k hk⟩,
      ⟨hmem2, fun k hk => lower_bound m a (Or.inr ha) (-(a - 1)) hT2 k hk⟩⟩

end

end MetaMathlibExt
