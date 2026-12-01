/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleParameter
public import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroupCard
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A product bound for Oesterlé's closing constants

For a fundamental discriminant `-d` with class number `h`, the primes `P(d)` dividing `d` other
than the largest satisfy `#P(d) ≤ log₂ h` and `∏_{p ∈ P} (1 - p^{-1/4})^{-2} ≤ C √h` for every
`P ⊆ P(d)`; also `h ≥ 1` and `1 ≤ m ≤ √(h/2) + 1` for Oesterlé's exponent `m`
(`MetaMathlibExt.OesterleFundamentalIdentity.exists_closingPrimes_bounds`). The file also has
helper inequalities for the closing constants `α₁, …, α₆`, used for their ratio.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Real Finset

-- The factor `(1 - p^{-1/4})^{-2}`.
private noncomputable def quarterFactor (p : ℕ) : ℝ := ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹

-- The threshold beyond which `(1 - p^{-1/4})^{-2} ≤ √2`.
private noncomputable def quarterThreshold : ℕ := ⌈(1 - (2 : ℝ) ^ (-(1 / 4) : ℝ))⁻¹ ^ 4⌉₊

-- Basic facts on `(1 - p^{-1/4})^{-2}` for a prime `p`.
private lemma quarterFactor_facts {p : ℕ} (hp : p.Prime) :
    1 ≤ quarterFactor p ∧ quarterFactor p ≤ quarterFactor 2 ∧
      (quarterThreshold ≤ p → quarterFactor p ≤ √2) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht1 : (p : ℝ) ^ (-(1 / 4) : ℝ) < 1 := rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have ht0 : 0 < (p : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  have hs1 : (2 : ℝ) ^ (-(1 / 4) : ℝ) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs0 : 0 < (2 : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  have hle : (p : ℝ) ^ (-(1 / 4) : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4) : ℝ) :=
    rpow_le_rpow_of_nonpos (by norm_num) h2 (by norm_num)
  refine ⟨?_, ?_, fun hT => ?_⟩
  · unfold quarterFactor
    rw [one_le_inv₀ (by nlinarith)]
    nlinarith
  · unfold quarterFactor
    exact inv_anti₀ (by nlinarith) (by nlinarith)
  · -- `p^{-1/4} ≤ 1 - 2^{-1/4}`
    set a := 1 - (2 : ℝ) ^ (-(1 / 4) : ℝ)
    have ha0 : 0 < a := by simp only [a]; linarith
    have hT' : a⁻¹ ^ 4 ≤ p := le_trans (Nat.le_ceil _) (by exact_mod_cast hT)
    have hpa : (p : ℝ) ^ (-(1 / 4) : ℝ) ≤ a := by
      have h4 : ((a⁻¹ ^ 4 : ℝ)) ^ (-(1 / 4) : ℝ) = a := by
        rw [← rpow_natCast, ← rpow_mul (by positivity)]
        norm_num [rpow_neg_one, ha0.le]
      calc (p : ℝ) ^ (-(1 / 4) : ℝ) ≤ (a⁻¹ ^ 4) ^ (-(1 / 4) : ℝ) :=
            rpow_le_rpow_of_nonpos (by positivity) hT' (by norm_num)
        _ = a := h4
    have hb : (2 : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 / 4) : ℝ) := by
      simp only [a] at hpa; linarith
    have hsq : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ (1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 := by
      have : ((2 : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 = (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [← this]
      exact pow_le_pow_left₀ hs0.le hb 2
    unfold quarterFactor
    calc ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ ≤ ((2 : ℝ) ^ (-(1 / 2) : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) hsq
      _ = √2 := by rw [rpow_neg (by norm_num), inv_inv, sqrt_eq_rpow]

-- `∏_{p ∈ P} (1 - p^{-1/4})^{-2} ≤ C √h` for distinct primes with `#P ≤ log₂ h + 1`.
private lemma prod_quarterFactor_le {h : ℕ} (hh : 1 ≤ h) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hcard : (P.card : ℝ) ≤ logb 2 h + 1) :
    ∏ p ∈ P, quarterFactor p ≤ quarterFactor 2 ^ quarterThreshold * √2 * √(h : ℝ) := by
  have hf1 : 1 ≤ quarterFactor 2 := (quarterFactor_facts Nat.prime_two).1
  rw [← prod_filter_mul_prod_filter_not P (fun p => p < quarterThreshold)]
  have hsmall : ∏ p ∈ P.filter (fun p => p < quarterThreshold), quarterFactor p ≤
      quarterFactor 2 ^ quarterThreshold := by
    calc ∏ p ∈ P.filter (fun p => p < quarterThreshold), quarterFactor p
        ≤ ∏ p ∈ P.filter (fun p => p < quarterThreshold), quarterFactor 2 :=
          prod_le_prod₀ (fun p hp => zero_le_one.trans
            (quarterFactor_facts (hP p (mem_filter.1 hp).1)).1)
            fun p hp => (quarterFactor_facts (hP p (mem_filter.1 hp).1)).2.1
      _ = quarterFactor 2 ^ (P.filter (fun p => p < quarterThreshold)).card := prod_const _
      _ ≤ quarterFactor 2 ^ quarterThreshold := by
          refine pow_le_pow_right₀ hf1 ?_
          calc (P.filter (fun p => p < quarterThreshold)).card ≤ (range quarterThreshold).card :=
                card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2
            _ = quarterThreshold := card_range _
  have hlarge : ∏ p ∈ P.filter (fun p => ¬ p < quarterThreshold), quarterFactor p ≤
      √2 * √(h : ℝ) := by
    calc ∏ p ∈ P.filter (fun p => ¬ p < quarterThreshold), quarterFactor p
        ≤ ∏ p ∈ P.filter (fun p => ¬ p < quarterThreshold), √2 :=
          prod_le_prod₀ (fun p hp => zero_le_one.trans
            (quarterFactor_facts (hP p (mem_filter.1 hp).1)).1)
            fun p hp => (quarterFactor_facts (hP p (mem_filter.1 hp).1)).2.2
              (not_lt.1 (mem_filter.1 hp).2)
      _ = √2 ^ (P.filter (fun p => ¬ p < quarterThreshold)).card := prod_const _
      _ ≤ √2 ^ P.card := pow_le_pow_right₀ (by rw [one_le_sqrt]; norm_num) (card_filter_le _ _)
      _ = (2 : ℝ) ^ ((P.card : ℝ) / 2) := by
          rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ ((logb 2 h + 1) / 2) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = √2 * √(h : ℝ) := by
          have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
          rw [← sqrt_mul (by norm_num), sqrt_eq_rpow,
            show (logb 2 h + 1) / 2 = (logb 2 h + 1) * (1 / 2) by ring, rpow_mul (by norm_num),
            rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num) hh0, rpow_one, mul_comm]
  calc (∏ p ∈ P.filter (fun p => p < quarterThreshold), quarterFactor p) *
        ∏ p ∈ P.filter (fun p => ¬ p < quarterThreshold), quarterFactor p
      ≤ quarterFactor 2 ^ quarterThreshold * (√2 * √(h : ℝ)) :=
        mul_le_mul hsmall hlarge (prod_nonneg fun p hp => zero_le_one.trans
          (quarterFactor_facts (hP p (mem_filter.1 hp).1)).1) (by positivity)
    _ = _ := by ring


-- The class number of a fundamental imaginary quadratic discriminant is positive.
private lemma one_le_gaussClassNumber {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    1 ≤ gaussClassNumber D := by
  obtain ⟨hneg, hfund⟩ := hD
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]⟩
  have h4 : D % 4 = 0 ∨ D % 4 = 1 := by
    rcases hfund with ⟨-, h1⟩ | ⟨m, rfl, -⟩
    · exact Or.inr h1
    · left; omega
  have : Fact (D % 4 = 0 ∨ D % 4 = 1) := ⟨h4⟩
  rw [← BinaryQuadraticForm.FormClass.card_posDefSubgroup hneg]
  have := BinaryQuadraticForm.FormClass.finite_posDefSubgroup hneg
  exact Nat.card_pos

-- `#P(d) ≤ log₂ h` (genus theory).
private lemma card_closingPrimes_le {d : ℕ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ))) :
    ((d.primeFactors.erase (d.primeFactors.sup id)).card : ℝ) ≤
      logb 2 (gaussClassNumber (-(d : ℤ))) := by
  have hh := one_le_gaussClassNumber hD
  have hv := card_primeFactors_sub_one_le_padicValNat_gaussClassNumber hD
  rw [Int.natAbs_neg, Int.natAbs_natCast] at hv
  have hcard : (d.primeFactors.erase (d.primeFactors.sup id)).card ≤ d.primeFactors.card - 1 := by
    rcases d.primeFactors.eq_empty_or_nonempty with he | hne
    · simp [he]
    · obtain ⟨i, hi, hsup⟩ := exists_mem_eq_sup _ hne id
      rw [hsup, id, card_erase_of_mem hi]
  have h2v : 2 ^ padicValNat 2 (gaussClassNumber (-(d : ℤ))) ≤ gaussClassNumber (-(d : ℤ)) :=
    Nat.le_of_dvd (by omega) (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _)
  rw [le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hh)]
  calc (2 : ℝ) ^ ((d.primeFactors.erase (d.primeFactors.sup id)).card : ℝ)
      ≤ (2 : ℝ) ^ (padicValNat 2 (gaussClassNumber (-(d : ℤ))) : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hcard.trans hv)
    _ ≤ gaussClassNumber (-(d : ℤ)) := by rw [rpow_natCast]; exact_mod_cast h2v

-- `1 ≤ m ≤ √(h/2) + 1` for Oesterlé's exponent `m`.
private lemma oesterleM_le {h : ℕ} (hh : 1 ≤ h) :
    1 ≤ oesterleM h ∧ oesterleM h ≤ √((h : ℝ) / 2) + 1 := by
  have H : ∃ m : ℕ, 1 ≤ m ∧ h ≤ 2 * (m ^ 2 + m) := ⟨h + 1, by omega, by nlinarith⟩
  have hs : (0 : ℝ) ≤ √((h : ℝ) / 2) := sqrt_nonneg _
  unfold oesterleM
  split_ifs with h4
  · refine ⟨by norm_num, ?_⟩
    have : (1 : ℝ) ≤ √((h : ℝ) / 2) := by
      rw [one_le_sqrt, h4]; norm_num
    linarith
  · have hspec : 1 ≤ oesterleMNat h := by unfold oesterleMNat; exact (Nat.find_spec H).1
    refine ⟨by exact_mod_cast hspec, ?_⟩
    rcases Nat.lt_or_ge (oesterleMNat h) 2 with hm | hm
    · have : (oesterleMNat h : ℝ) ≤ 1 := by exact_mod_cast (show oesterleMNat h ≤ 1 by omega)
      linarith
    · have hmin : ¬ (1 ≤ oesterleMNat h - 1 ∧ h ≤ 2 * ((oesterleMNat h - 1) ^ 2 +
          (oesterleMNat h - 1))) := by
        unfold oesterleMNat at hm ⊢
        exact Nat.find_min H (by omega)
      have hlt : 2 * (oesterleMNat h - 1) ^ 2 < h := by
        by_contra hc
        exact hmin ⟨by omega, by nlinarith⟩
      have hlt' : ((oesterleMNat h : ℝ) - 1) ^ 2 < (h : ℝ) / 2 := by
        have : ((oesterleMNat h - 1 : ℕ) : ℝ) = (oesterleMNat h : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [← this, lt_div_iff₀ (by norm_num)]
        exact_mod_cast (by linarith : (oesterleMNat h - 1) ^ 2 * 2 < h)
      have := (lt_sqrt (by linarith [(show (1 : ℝ) ≤ oesterleMNat h by exact_mod_cast hspec)])).2
        hlt'
      linarith



-- `(1 + a)(1 + b)/(1 - b) ≤ (1 + ε)²/(1 - ε)` for `0 ≤ a, b ≤ ε < 1`.
lemma closing_alphaOne_le {a b ε : ℝ} (ha : 0 ≤ a) (haε : a ≤ ε) (hb : 0 ≤ b) (hbε : b ≤ ε)
    (hε : ε < 1) : (1 + a) * (1 + b) / (1 - b) ≤ (1 + ε) ^ 2 / (1 - ε) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : (1 + a) * ((1 + b) * (1 - ε)) ≤ (1 + ε) * ((1 + b) * (1 - ε)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h2 : (1 + ε) * ((1 + b) * (1 - ε)) ≤ (1 + ε) * ((1 + ε) * (1 - b)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith [h1, h2]

-- Facts on `t = V^{-1/4}` for `V ≥ e²` with `|V^{-1/4} log V| ≤ ε`.
lemma closing_quarter_facts {V ε : ℝ} (hVe : exp 2 ≤ V) (hid : |V ^ (-(1 / 4) : ℝ) * log V| ≤ ε) :
    1 < V ∧ 2 ≤ log V ∧ 0 ≤ V ^ (-(1 / 4) : ℝ) ∧ V ^ (-(1 / 4) : ℝ) ≤ ε / 2 ∧
      V ^ (-(1 / 4) : ℝ) * log V ≤ ε ∧ V ^ (-(1 / 2) : ℝ) = (V ^ (-(1 / 4) : ℝ)) ^ 2 ∧
      V⁻¹ = (V ^ (-(1 / 4) : ℝ)) ^ 4 := by
  have hV1 : 1 < V := lt_of_lt_of_le (by have := add_one_le_exp (2 : ℝ); linarith) hVe
  have hlogV : 2 ≤ log V := by rw [le_log_iff_exp_le (by linarith)]; exact hVe
  have ht0 : 0 ≤ V ^ (-(1 / 4) : ℝ) := by positivity
  have htl := (abs_le.1 hid).2
  refine ⟨hV1, hlogV, ht0, by nlinarith, htl, ?_, ?_⟩
  · rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  · rw [← rpow_natCast, ← rpow_mul (by linarith), ← rpow_neg_one]; norm_num

-- The bound for `α₅` from its error terms.
lemma closing_alphaFive_bound {ε a b x y k₄ k₆ : ℝ} (hε1 : ε ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a ≤ ε) (hb0 : 0 ≤ b) (hb : b ≤ ε) (hk₄ : 0 ≤ k₄) (hk₆ : 0 ≤ k₆) (hx0 : 0 ≤ x)
    (hx : x ≤ ε) (hy0 : 0 ≤ y) (hy : y ≤ ε) :
    0 ≤ (1 + a) * (1 + b) / (1 - b) + k₄ * x + k₆ * y ∧
      (1 + a) * (1 + b) / (1 - b) + k₄ * x + k₆ * y ≤ (1 + ε) ^ 2 / (1 - ε) + (k₄ + k₆) * ε := by
  have h1 : 0 ≤ (1 + a) * (1 + b) / (1 - b) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 := closing_alphaOne_le ha0 ha hb0 hb (by linarith)
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx hk₄, mul_le_mul_of_nonneg_left hy hk₆]

-- `α₄ ≤ 5` for `t ≤ 1/200`.
lemma closing_alphaFour_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 200) :
    0 ≤ (1 + t ^ 2) ^ 2 / (1 - t) ^ 4 ∧ (1 + t ^ 2) ^ 2 / (1 - t) ^ 4 ≤ 5 := by
  have h1 : (1 + t ^ 2) ^ 2 ≤ 4 := by
    have : t ^ 2 ≤ 1 := by nlinarith
    have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + t ^ 2 ≤ 2) 2
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have h2 : (4 : ℝ) / 5 ≤ (1 - t) ^ 4 := by
    have : (199 : ℝ) / 200 ≤ 1 - t := by linarith
    have := pow_le_pow_left₀ (by norm_num) this 4
    have h45 : (4 : ℝ) / 5 ≤ (199 / 200) ^ 4 := by norm_num
    linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

-- The bound for `α₆` from its error terms.
lemma closing_alphaSix_bound {ε t lV S G L c2 κ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (ht0 : 0 ≤ t) (ht : t ≤ ε / 2) (htl : t * lV ≤ ε) (hS : -4 * G ≤ S)
    (hG : G ≤ ε * L) (hL : 1 ≤ L) (hc2 : -(ε * L) ≤ c2) (hκ : κ ≤ ε * L) :
    (1 - 2 * ε) * (1 - 14 * ε) ≤
      ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 * (1 + (S - 4 * t ^ 2 / (1 - t ^ 4) * lV + c2 - κ) / L) := by
  have ht1 : t ≤ 1 := by linarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht4 : t ^ 4 ≤ t := by nlinarith [pow_le_one₀ ht0 ht1 (n := 3)]
  have hA₃ : 4 * t ^ 2 / (1 - t ^ 4) * lV ≤ 8 * ε := by
    have h1 : t ^ 2 * lV ≤ ε := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hbr : 1 - 14 * ε ≤ 1 + (S - 4 * t ^ 2 / (1 - t ^ 4) * lV + c2 - κ) / L := by
    have : -(14 * ε) * L ≤ S - 4 * t ^ 2 / (1 - t ^ 4) * lV + c2 - κ := by nlinarith
    have := (le_div_iff₀ (by linarith)).2 this
    linarith
  have hα₂ : 1 - 2 * ε ≤ ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 := by
    have h1 : 1 - ε ≤ (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [pow_le_pow_left₀ (by linarith) h1 2]
  exact mul_le_mul hα₂ hbr (by linarith) (by positivity)

-- The product over the primes of `P(d)` at least `U` is at most `1 + ε`.
lemma closing_prod_above_le {Q : Finset ℕ} {U B ε : ℝ} (hU1 : 1 ≤ U) (hQ : ∀ p ∈ Q, U ≤ p)
    (hcard : (Q.card : ℝ) ≤ B) (he : (1 + U ^ (-(1 / 2) : ℝ)) ^ B ≤ 1 + ε) :
    1 ≤ ∏ p ∈ Q, (1 + 1 / (p : ℝ)) ∧ ∏ p ∈ Q, (1 + 1 / (p : ℝ)) ≤ 1 + ε := by
  have hU0 : 0 < U := by linarith
  set x := U ^ (-(1 / 2) : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hpx : ∀ p ∈ Q, 1 + 1 / (p : ℝ) ≤ 1 + x := fun p hp => by
    have h1 : 1 / (p : ℝ) ≤ 1 / U := one_div_le_one_div_of_le hU0 (hQ p hp)
    have h2 : 1 / U ≤ x := by
      simp only [x]
      rw [rpow_neg hU0.le, ← sqrt_eq_rpow, one_div]
      refine inv_anti₀ (sqrt_pos.2 hU0) ?_
      calc √U ≤ √(U ^ 2) := sqrt_le_sqrt (by nlinarith)
        _ = U := sqrt_sq hU0.le
    linarith
  refine ⟨one_le_prod₀ fun p _ => by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith, ?_⟩
  calc ∏ p ∈ Q, (1 + 1 / (p : ℝ)) ≤ ∏ p ∈ Q, (1 + x) :=
        prod_le_prod₀ (fun p _ => by positivity) hpx
    _ = (1 + x) ^ (Q.card : ℝ) := by rw [prod_const, rpow_natCast]
    _ ≤ (1 + x) ^ B := rpow_le_rpow_of_exponent_le (by linarith) hcard
    _ ≤ 1 + ε := he

-- The `c₃ α₄` term of `α₆` is at most `ε log d`.
lemma closing_kappa_le {c₃ A₄ n Pq C h lam L ε : ℝ} (hA₄0 : 0 ≤ A₄) (hA₄ : A₄ ≤ 5) (hn : 0 < n)
    (hPq0 : 0 ≤ Pq) (hPq : Pq ≤ C * √h) (hC : 0 ≤ C) (hh : 1 ≤ h)
    (hlam : |c₃| * 5 / n * C ≤ ε * lam) (hL : lam * h ≤ L) (hε : 0 ≤ ε) :
    c₃ * A₄ / n * Pq ≤ ε * L := by
  have hsqrt : √h ≤ h := by
    calc √h ≤ √(h ^ 2) := sqrt_le_sqrt (by nlinarith)
      _ = h := sqrt_sq (by linarith)
  calc c₃ * A₄ / n * Pq ≤ |c₃| * 5 / n * (C * √h) := by
        have : c₃ * A₄ ≤ |c₃| * 5 :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hA₄0]; exact
            mul_le_mul_of_nonneg_left hA₄ (abs_nonneg _))
        exact mul_le_mul (div_le_div_of_nonneg_right this hn.le) hPq hPq0 (by positivity)
    _ = |c₃| * 5 / n * C * √h := by ring
    _ ≤ |c₃| * 5 / n * C * h := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ ε * lam * h := mul_le_mul_of_nonneg_right hlam (by linarith)
    _ ≤ ε * L := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL hε

/-- **A product bound for the closing constants.** There is a constant `C ≥ 0` with the following
property. Let `-d` be a fundamental discriminant, `h = h(-d)` its class number, `m` Oesterlé's
exponent (`oesterleM h`) and `P(d)` the set of primes dividing `d` other than the largest one.
Then `h ≥ 1`, `#P(d) ≤ log₂ h`, `1 ≤ m ≤ √(h/2) + 1`, and for every `P ⊆ P(d)`
`∏_{p ∈ P} (1 - p^{-1/4})^{-2} ≤ C √h`.

This supplies the bound for the product in Oesterlé's `α₆` used for the ratio of the closing
constants: each factor is at most `√2` once `p ≥ (1 - 2^{-1/4})^{-4}`, the finitely many smaller
primes contribute a constant, and `√2^{#P} ≤ √(2h)`. The bound `#P(d) ≤ log₂ h` is genus theory
(`card_primeFactors_sub_one_le_padicValNat_gaussClassNumber`), and `m ≤ √(h/2) + 1` is the
minimality of `m` (recomputed; the source states the estimates without proof).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, `λ₀` and `c₇(λ)` (p. 319, "on vérifie
aisément ... en utilisant que le cardinal de `P(d)` est majoré par la valuation 2-adique de `h`").
-/
theorem exists_closingPrimes_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ,
    ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
    1 ≤ gaussClassNumber (-(d : ℤ)) ∧
      ((d.primeFactors.erase (d.primeFactors.sup id)).card : ℝ) ≤
        logb 2 (gaussClassNumber (-(d : ℤ))) ∧
      1 ≤ oesterleM (gaussClassNumber (-(d : ℤ))) ∧
      oesterleM (gaussClassNumber (-(d : ℤ))) ≤ √((gaussClassNumber (-(d : ℤ)) : ℝ) / 2) + 1 ∧
      ∀ P ⊆ d.primeFactors.erase (d.primeFactors.sup id),
        ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ ≤
          C * √(gaussClassNumber (-(d : ℤ)) : ℝ) := by
  refine ⟨quarterFactor 2 ^ quarterThreshold * √2, by
    have := (quarterFactor_facts Nat.prime_two).1; positivity, fun d hD => ?_⟩
  have hh := one_le_gaussClassNumber hD
  have hcard := card_closingPrimes_le hD
  obtain ⟨hm1, hm2⟩ := oesterleM_le hh
  refine ⟨hh, hcard, hm1, hm2, fun P hP => ?_⟩
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase (hP hp))
  have hPcard : (P.card : ℝ) ≤ logb 2 (gaussClassNumber (-(d : ℤ)) : ℝ) + 1 := by
    have : (P.card : ℝ) ≤ (d.primeFactors.erase (d.primeFactors.sup id)).card := by
      exact_mod_cast card_le_card hP
    linarith
  exact prod_quarterFactor_le hh hPprime hPcard

end OesterleFundamentalIdentity
end MetaMathlibExt
