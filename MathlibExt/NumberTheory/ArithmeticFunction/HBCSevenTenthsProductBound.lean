/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.HBCHalfPrimeProductBounds

/-!
# Stone's product bound at seven tenths

An admissible tuple either satisfies a calibrating bound at a prefix of length at least three,
or starts with one of four short prefixes. In the short cases, remove the prefix and apply the
existing bound at a fraction with denominator one greater than its numerator.

## References

* Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24 (2024),
  Article A114, Lemma 4 and the preceding example (pp. 16–18).
  https://math.colgate.edu/~integers/y114/y114.pdf
* The prefix bound, its transfer to a new base, and the product reindexing follow the
  formalisation in `MathlibExt/NumberTheory/ArithmeticFunction/HBCHalfPrimeProductBounds.lean`.
-/

namespace MetaMathlibExt

open Finset

/-- **Product bound for HBC-admissible tuples at $7/10$.** Let $k \ge 3$ and let
$y_1 < y_2 < \dots < y_k$ be positive integers with
$\prod_{i=1}^{k} (1 - 1/y_i) \le 7/10 < \prod_{i=1}^{k-1} (1 - 1/y_i)$. Then
$\prod_{i=1}^{k} y_i \le \frac{2}{7}\bigl(\sqrt{15}^{\,2^k} - \sqrt{15}^{\,2^{k-1}}\bigr)$.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 4. -/
public theorem hbcAdmissible_seven_tenths_prod_le (k : ℕ) (hk : 3 ≤ k) (y : ℕ → ℕ)
    (hy0 : 0 < y 1) (hmono : ∀ i, 1 ≤ i → i < k → y i < y (i + 1))
    (hle : ∏ i ∈ Finset.Icc 1 k, (1 - 1 / (y i : ℝ)) ≤ 7 / 10)
    (hlt : 7 / 10 < ∏ i ∈ Finset.Icc 1 (k - 1), (1 - 1 / (y i : ℝ))) :
    ∏ i ∈ Finset.Icc 1 k, (y i : ℝ) ≤
      2 / 7 * (Real.sqrt 15 ^ 2 ^ k - Real.sqrt 15 ^ 2 ^ (k - 1)) := by
  let u (i : ℕ) := y (1 + i)
  let Y (i : ℕ) : ℝ := u i
  let f (i : ℕ) : ℝ := 1 - 1 / Y i
  let F (j : ℕ) (x : ℝ) := x ^ (2 ^ j : ℕ) - x ^ (2 ^ (j - 1) : ℕ)
  have hI (g : ℕ → ℝ) (m : ℕ) : ∏ i ∈ Icc 1 m, g i = ∏ i ∈ range m, g (1 + i) := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  have split (g : ℕ → ℝ) (t m : ℕ) (ht : t ≤ m) :
      ∏ i ∈ range m, g i = (∏ i ∈ range t, g i) * ∏ i ∈ range (m - t), g (t + i) := by
    rw [← prod_range_add, Nat.add_sub_cancel' ht]
  have pair (g : ℕ → ℝ) : ∏ i ∈ range 2, g i = g 0 * g 1 := by
    rw [show range 2 = {0, 1} by decide, prod_insert (by decide), prod_singleton]
  have hu_mono (i : ℕ) (hi : i + 1 < k) : u i < u (i + 1) := by
    simpa only [u, Nat.add_assoc] using hmono (1 + i) (by omega) (by omega)
  have hu_pos (i : ℕ) (hi : i < k) : 0 < u i := by
    induction i with
    | zero => simpa [u] using hy0
    | succ i ih => exact (ih (by omega)).trans (hu_mono i hi)
  have hleR : ∏ i ∈ range k, f i ≤ 7 / 10 := by simpa only [hI, f, Y, u] using hle
  have hltR : 7 / 10 < ∏ i ∈ range (k - 1), f i := by simpa only [hI, f, Y, u] using hlt
  have hf₀ (i : ℕ) : 0 ≤ f i := Nat.one_sub_one_div_cast_nonneg (u i)
  have hf₁ (i : ℕ) : f i ≤ 1 := sub_le_self _ (by positivity : 0 ≤ 1 / Y i)
  have hfirst : 7 / 10 < f 0 := by
    have hp := hltR
    rw [split f 1 (k - 1) (by omega), prod_range_one] at hp
    have hrest : ∏ i ∈ range (k - 1 - 1), f (1 + i) ≤ 1 :=
      prod_le_one₀ (fun i _ => hf₀ (1 + i)) (fun i _ => hf₁ (1 + i))
    exact hp.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrest (hf₀ 0))
  have hmin : 4 ≤ u 0 := by
    by_contra! hsmall
    have hsmall' : Y 0 ≤ 3 := by exact_mod_cast (show u 0 ≤ 3 by omega)
    have h0 : 0 < Y 0 := by exact_mod_cast hu_pos 0 (by omega)
    change (7 : ℝ) / 10 < 1 - 1 / Y 0 at hfirst
    linarith only [hfirst, one_div_le_one_div_of_le h0 hsmall']
  -- Removing a prefix whose reciprocal product rescales 7/10 to a/(a+1).
  have peel (t a : ℕ) (ht : t < k) (ha : 0 < a)
      (hratio : (∏ i ∈ range t, f i) * ((a : ℝ) / (a + 1)) = 7 / 10)
      (hpos : 0 < ∏ i ∈ range t, f i) :
      7 * (∏ i ∈ range k, Y i) ≤ (7 * (∏ i ∈ range t, Y i) / a) * F (k - t) (a + 1) := by
    have hh := hleR
    rw [split f t k ht.le, ← hratio] at hh
    have hh' := hltR
    rw [split f t (k - 1) (by omega), ← hratio,
      show k - 1 - t = k - t - 1 by omega] at hh'
    obtain ⟨j, hj1, hjk, -, hproper, hfull⟩ :=
      hbcAdmissible_exists_prefix_bound (k - t) a 1 (fun i => u (t + i)) ha (by decide) (by omega)
        (fun i hi => by simpa only [Nat.add_assoc] using hu_mono (t + i) (by omega))
        (by simpa only [Nat.add_zero] using hu_pos t ht)
        (by simpa only [Nat.cast_one] using le_of_mul_le_mul_left hh hpos)
        (by simpa only [Nat.cast_one] using lt_of_mul_lt_mul_left hh' hpos.le)
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    have hb : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith only [haR]
    have htail : (a : ℝ) * (∏ i ∈ range (k - t), Y (t + i)) ≤ F (k - t) (a + 1) :=
      hbcAdmissible_range_bound (d := 1) (α := (a : ℝ) + 1) hj1 hjk le_rfl hb
        (by simpa only [Nat.cast_one, div_one, one_mul] using hproper)
        (by simpa only [Nat.cast_one, div_one, one_mul] using hfull) (by simp)
    rw [split Y t k ht.le]
    calc
      _ = (7 * (∏ i ∈ range t, Y i) / a) * ((a : ℝ) * ∏ i ∈ range (k - t), Y (t + i)) := by
        field_simp [haR.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have exp_split (n t : ℕ) (hn : 3 ≤ n) (ht : t ≤ 3) :
      (2 : ℕ) ^ (n - t) = 2 ^ (3 - t) * 2 ^ (n - 3) := by
    rw [← pow_add]
    congr 1 <;> omega
  have scale {a b c : ℝ} {e : ℕ} (he : 1 ≤ e) (ha : 1 ≤ a) (hb : 0 ≤ b)
      (hab : a * b ≤ c) : a * b ^ e ≤ c ^ e := by
    calc
      _ ≤ a ^ e * b ^ e := mul_le_mul_of_nonneg_right
        ((pow_one a).symm.le.trans (pow_le_pow_right₀ ha he)) (pow_nonneg hb _)
      _ = (a * b) ^ e := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) hb) hab _
  let e := (2 : ℕ) ^ (k - 3)
  let B := ((15 : ℝ) ^ 4) ^ e
  let C := ((15 : ℝ) ^ 2) ^ e
  have he : 1 ≤ e := by
    change 0 < e
    dsimp [e]
    positivity
  have hE₀ : (2 : ℕ) ^ k = 8 * e := exp_split k 0 hk (by decide)
  have hE₁ : (2 : ℕ) ^ (k - 1) = 4 * e := exp_split k 1 hk (by decide)
  have hE₂ : (2 : ℕ) ^ (k - 2) = 2 * e := exp_split k 2 hk (by decide)
  have hsq (n : ℕ) : Real.sqrt 15 ^ (2 * n) = (15 : ℝ) ^ n := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  have h8 : Real.sqrt 15 ^ 8 = (15 : ℝ) ^ 4 := hsq 4
  have h4 : Real.sqrt 15 ^ 4 = (15 : ℝ) ^ 2 := hsq 2
  have hF₀ : F k (Real.sqrt 15) = B - C := by
    dsimp only [F, B, C]
    rw [hE₀, hE₁, pow_mul (Real.sqrt 15) 8 e, pow_mul (Real.sqrt 15) 4 e, h8, h4]
  have hF₁ : F (k - 1) 15 = B - C := by
    dsimp only [F, B, C]
    rw [hE₁, show k - 1 - 1 = k - 2 by omega, hE₂, pow_mul (15 : ℝ) 4 e, pow_mul (15 : ℝ) 2 e]
  have hC : 2 ≤ C := by
    calc
      (2 : ℝ) ≤ 15 ^ (2 : ℕ) := by norm_num
      _ ≤ C := by exact (pow_one ((15 : ℝ) ^ 2)).symm.le.trans (pow_le_pow_right₀ (by norm_num) he)
  have hCC : C * C = B := by
    dsimp only [C, B]
    rw [← mul_pow]
    norm_num
  have hBC : B ≤ 2 * (B - C) := by
    have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ C by positivity)
    rw [hCC] at h
    linarith only [h]
  have hgoal_small (t : ℕ) (ht : t ≤ 3) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
      (hbase : a * b ^ (2 ^ (3 - t) : ℕ) ≤ (15 : ℝ) ^ 4)
      (h : 7 * (∏ i ∈ range k, Y i) ≤ a * F (k - t) b) :
      7 * (∏ i ∈ range k, Y i) ≤ 2 * (B - C) := by
    calc
      _ ≤ _ := h
      _ ≤ a * b ^ (2 ^ (k - t) : ℕ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hb _)) (by linarith)
      _ = a * (b ^ (2 ^ (3 - t) : ℕ)) ^ e := by rw [exp_split k t hk ht, pow_mul b]
      _ ≤ B := scale he ha (pow_nonneg hb _) hbase
      _ ≤ _ := hBC
  rw [hI (fun i => (y i : ℝ)) k]
  change (∏ i ∈ range k, Y i) ≤ 2 / 7 * F k (Real.sqrt 15)
  rw [hF₀]
  suffices h : 7 * (∏ i ∈ range k, Y i) ≤ 2 * (B - C) by linarith only [h]
  have hsum : (7 : ℝ) + 3 = 10 := by norm_num
  obtain ⟨j, hj1, hjk, hpre, hproper, hfull⟩ :=
    hbcAdmissible_exists_prefix_bound k 7 3 u (by decide) (by decide) (by omega) hu_mono
      (hu_pos 0 (by omega)) (by simpa only [Nat.cast_ofNat, hsum] using hleR)
      (by simpa only [Nat.cast_ofNat, hsum] using hltR)
  simp only [Nat.cast_ofNat, hsum] at hpre hproper hfull
  by_cases hj3 : 3 ≤ j
  · have hpow_pos : 1 ≤ (2 : ℕ) ^ (j - 3) := by
      change 0 < (2 : ℕ) ^ (j - 3)
      positivity
    have hbase : (3 : ℝ) * (10 / 3) ^ (2 ^ j : ℕ) ≤ Real.sqrt 15 ^ (2 ^ j : ℕ) := by
      rw [show (2 : ℕ) ^ j = 8 * 2 ^ (j - 3) from exp_split j 0 hj3 (by decide),
        pow_mul (10 / 3 : ℝ) 8, pow_mul (Real.sqrt 15) 8, h8]
      exact scale hpow_pos (by norm_num) (by positivity) (by norm_num)
    have h := hbcAdmissible_range_bound hj1 hjk (by norm_num) (by norm_num) hproper hfull hbase
    change 7 * (∏ i ∈ range k, Y i) ≤ F k (Real.sqrt 15) at h
    rw [hF₀] at h
    linarith only [h, hBC, show 0 ≤ B by positivity]
  · have small : u 0 = 4 ∨ u 0 = 5 ∨ (u 0 = 6 ∧ (u 1 = 7 ∨ u 1 = 8)) := by
      obtain hj | hj : j = 1 ∨ j = 2 := by omega
      · rw [hj, prod_range_one] at hpre
        have h0 : (u 0 : ℝ) < 5 := by norm_num at hpre; linarith only [hpre]
        have h0' : u 0 < 5 := by exact_mod_cast h0
        exact Or.inl (by omega)
      · rw [hj, pair] at hpre
        have hp : (u 0 : ℝ) * (u 1 : ℝ) < 53 := by norm_num at hpre; linarith only [hpre]
        have hp' : u 0 * u 1 < 53 := by exact_mod_cast hp
        have h01 := hu_mono 0 (by omega)
        by_cases h6 : 6 ≤ u 0
        · have he6 : u 0 = 6 := by
            by_contra hn
            have h56 : 7 * 8 ≤ u 0 * u 1 := Nat.mul_le_mul (by omega) (by omega)
            omega
          have h8' : u 1 ≤ 8 := by
            by_contra! hn
            have h54 : 6 * 9 ≤ u 0 * u 1 := Nat.mul_le_mul h6 (by omega)
            omega
          exact Or.inr (Or.inr ⟨he6, by omega⟩)
        · omega
    rcases small with h0 | h0 | ⟨h0, h1 | h1⟩
    · have h := peel 1 14 (by omega) (by decide) (by norm_num [prod_range_one, f, Y, h0])
        (by norm_num [prod_range_one, f, Y, h0])
      have h' : 7 * (∏ i ∈ range k, Y i) ≤ 2 * F (k - 1) 15 := by
        simpa only [prod_range_one, Y, h0, Nat.cast_ofNat,
          show (7 : ℝ) * 4 / 14 = 2 by norm_num, show (14 : ℝ) + 1 = 15 by norm_num] using h
      simpa only [hF₁] using h'
    · have h := peel 1 7 (by omega) (by decide) (by norm_num [prod_range_one, f, Y, h0])
        (by norm_num [prod_range_one, f, Y, h0])
      have h' : 7 * (∏ i ∈ range k, Y i) ≤ 5 * F (k - 1) 8 := by
        simpa only [prod_range_one, Y, h0, Nat.cast_ofNat,
          show (7 : ℝ) * 5 / 7 = 5 by norm_num, show (7 : ℝ) + 1 = 8 by norm_num] using h
      exact hgoal_small 1 (by decide) (by norm_num) (by norm_num) (by norm_num) h'
    · have h := peel 2 49 (by omega) (by decide) (by norm_num [pair, f, Y, h0, h1])
        (by norm_num [pair, f, Y, h0, h1])
      have h' : 7 * (∏ i ∈ range k, Y i) ≤ 6 * F (k - 2) 50 := by
        simpa only [pair, Y, h0, h1, Nat.cast_ofNat,
          show (7 : ℝ) * (6 * 7) / 49 = 6 by norm_num, show (49 : ℝ) + 1 = 50 by norm_num] using h
      exact hgoal_small 2 (by decide) (by norm_num) (by norm_num) (by norm_num) h'
    · have h := peel 2 24 (by omega) (by decide) (by norm_num [pair, f, Y, h0, h1])
        (by norm_num [pair, f, Y, h0, h1])
      have h' : 7 * (∏ i ∈ range k, Y i) ≤ 14 * F (k - 2) 25 := by
        simpa only [pair, Y, h0, h1, Nat.cast_ofNat,
          show (7 : ℝ) * (6 * 8) / 24 = 14 by norm_num, show (24 : ℝ) + 1 = 25 by norm_num] using h
      exact hgoal_small 2 (by decide) (by norm_num) (by norm_num) (by norm_num) h'

end MetaMathlibExt
