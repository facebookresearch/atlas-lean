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
(`MetaMathlibExt.OesterleFundamentalIdentity.exists_closingPrimes_bounds`).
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
private lemma oesterleM_le (h : ℕ) :
    1 ≤ oesterleM h ∧ oesterleM h ≤ √((h : ℝ) / 2) + 1 := by
  refine ⟨(oesterleM_spec h).1, ?_⟩
  have hs : (0 : ℝ) ≤ √((h : ℝ) / 2) := sqrt_nonneg _
  unfold oesterleM
  split_ifs with h4
  · have : (1 : ℝ) ≤ √((h : ℝ) / 2) := by
      rw [one_le_sqrt, h4]; norm_num
    linarith
  · have hspec : 1 ≤ oesterleMNat h := (isLeast_oesterleMNat h).1.1
    rcases Nat.lt_or_ge (oesterleMNat h) 2 with hm | hm
    · have : (oesterleMNat h : ℝ) ≤ 1 := by exact_mod_cast (show oesterleMNat h ≤ 1 by omega)
      linarith
    · have hmin : ¬ (1 ≤ oesterleMNat h - 1 ∧ h ≤ 2 * ((oesterleMNat h - 1) ^ 2 +
          (oesterleMNat h - 1))) := fun hc =>
        absurd ((isLeast_oesterleMNat h).2 hc) (by omega)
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
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, `λ₀` and `c₇(λ)` (p. 319, "Compte tenu du
fait que le cardinal de `P(d)` est majoré par la valuation 2-adique de `h`, on vérifie aisément
que…").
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
  obtain ⟨hm1, hm2⟩ := oesterleM_le (gaussClassNumber (-(d : ℤ)))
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
