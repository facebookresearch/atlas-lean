/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Basic

/-!
# The terms over a set of primes in the closing constants of Oesterlé's proof

Two estimates for `MathlibExt.NumberTheory.QuadraticForms.OesterleClosingEstimates`, which reaches
them with `import all`; every declaration here is private. Let `P` be a finite set of primes with
at most `log₂ h + 1` elements, `h ≥ 1`, `λ > 0` and `log d ≥ λh`.

* `prod_div_log_le`:
  `(log d)⁻¹ ∏_{p ∈ P} (1 - p^{-1/4})^{-2} ≤ 2A/λ`, with `A = ∏_{p < 137} (1 - p^{-1/4})^{-2}`.
  Every factor is at least `1` and the factors at the primes `p ≥ 137` are at most `2`, so the
  product is at most `A · 2^{#P} ≤ 2Ah`.
* `sum_div_log_le`:
  `(log d)⁻¹ ∑_{p ∈ P} p^{-1/2} log p/(1 - p⁻¹) ≤ 12/λ`, by counting: at most `3h` terms in
  `[0, 4]`.
-/

@[expose] public section

set_option autoImplicit false
-- Every declaration here is private, for `OesterleClosingEstimates` to reach with `import all`.
set_option linter.privateModule false

open Real

namespace MetaMathlibExt.OesterleClosing

-- `log₂ h + 1 ≤ 3h` for `h ≥ 1`, from `h < 2 ^ h`.
private theorem logb_two_add_one_le {h : ℕ} (hh : 1 ≤ h) : logb 2 h + 1 ≤ 3 * (h : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h1 : (h : ℝ) < 2 ^ h := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : logb 2 h < h := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by linarith) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  linarith

-- For `1 ≤ h`, `0 < λ` and `0 ≤ C`: a sum over a finite set of primes of terms in `[0, C]`,
-- divided by `log d ≥ λ h`, is at most `3C/λ` when the set has at most `log₂ h + 1` elements.
private theorem sum_div_log_le_of_mem {P : Finset ℕ} {f : ℕ → ℝ} {C lam d : ℝ} {h : ℕ}
    (hh : 1 ≤ h) (hlam : 0 < lam) (hC : 0 ≤ C) (hcard : (P.card : ℝ) ≤ logb 2 h + 1)
    (hd : lam * h ≤ log d) (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ C) :
    0 ≤ (log d)⁻¹ * ∑ p ∈ P, f p ∧ (log d)⁻¹ * ∑ p ∈ P, f p ≤ 3 * C / lam := by
  have hL : 0 < log d := lt_of_lt_of_le (by positivity) hd
  have hs0 : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg fun p hp => (hf p hp).1
  have hs : ∑ p ∈ P, f p ≤ P.card * C := by
    have := Finset.sum_le_sum fun p hp => (hf p hp).2
    simpa [mul_comm] using this
  have hcard' : (P.card : ℝ) ≤ 3 * h := hcard.trans (logb_two_add_one_le hh)
  refine ⟨mul_nonneg (inv_nonneg.mpr hL.le) hs0, ?_⟩
  rw [inv_mul_le_iff₀ hL, ← mul_div_assoc, le_div_iff₀ hlam]
  nlinarith [mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right hcard' hC)) hlam.le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 3 * C by positivity)]

-- The terms of the sum: for a prime `p`, `0 ≤ p^{-1/2} log p / (1 - p⁻¹) ≤ 4`.
private theorem rpow_mul_log_div_mem {p : ℕ} (hp : p.Prime) :
    0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ∧
      (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hp0 (by norm_num)]; linarith
  have hden : 1 / 2 ≤ 1 - (p : ℝ)⁻¹ := by linarith
  have hlogp : 0 ≤ log p := log_nonneg (by linarith)
  have hsqrt : (p : ℝ) ^ (-(1 / 2) : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← rpow_add hp0]
    norm_num
  have hlog : log p ≤ (p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := log_le_rpow_div hp0.le (by norm_num)
  have hpos : 0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have hnum : (p : ℝ) ^ (-(1 / 2) : ℝ) * log p ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hlog hpos
    rw [mul_div_assoc', hsqrt] at this
    linarith
  have hnum0 : 0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) * log p := mul_nonneg hpos hlogp
  refine ⟨div_nonneg hnum0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

-- The factors of the product: for a prime `p`, `1 ≤ ((1 - p^{-1/4})^2)⁻¹`.
private theorem one_le_inv_one_sub_rpow_sq {p : ℕ} (hp : p.Prime) :
    1 ≤ ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx1 : (p : ℝ) ^ (-(1 / 4) : ℝ) < 1 := rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hx0 : 0 < (p : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  have hpos : 0 < (1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 := pow_pos (by linarith) 2
  rw [one_le_inv₀ hpos]
  nlinarith

-- For `p ≥ 137`, `((1 - p^{-1/4})^2)⁻¹ ≤ 2`: `p^{1/4} ≥ 3.42` and `(1 - 1/3.42)² ≥ 1/2`.
private theorem inv_one_sub_rpow_sq_le_two {p : ℕ} (hp : 137 ≤ p) :
    ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ ≤ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set x := (p : ℝ) ^ (1 / 4 : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hx4 : x ^ 4 = p := by
    rw [hx, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have hneg : (p : ℝ) ^ (-(1 / 4) : ℝ) = x⁻¹ := by rw [hx, rpow_neg hp0.le]
  have h137 : (137 : ℝ) ≤ x ^ 4 := by rw [hx4]; exact_mod_cast hp
  have hx342 : (342 / 100 : ℝ) ≤ x := by
    by_contra hlt
    have : x ^ 4 < (342 / 100) ^ 4 := pow_lt_pow_left₀ (not_le.mp hlt) hx0.le (by norm_num)
    norm_num at this
    linarith
  have hy : x⁻¹ ≤ 100 / 342 := by
    rw [inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have hy0 : 0 < x⁻¹ := inv_pos.2 hx0
  have hsq : 1 / 2 ≤ (1 - x⁻¹) ^ 2 := by nlinarith
  rw [hneg]
  calc ((1 - x⁻¹) ^ 2)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hsq
    _ = 2 := by norm_num

-- For a finite set `P` of primes, `∏_{p ∈ P} (1 - p^{-1/4})^{-2} ≤ A · 2^{#P}`, where `A` is the
-- product over the primes `p < 137`.
private theorem prod_inv_one_sub_rpow_sq_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ ≤
      (∏ p ∈ Finset.range 137 with p.Prime, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) *
        2 ^ P.card := by
  set f : ℕ → ℝ := fun p => ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ with hf
  have h1 : ∀ p, p.Prime → 1 ≤ f p := fun p hp => one_le_inv_one_sub_rpow_sq hp
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p < 137)]
  have hsub : P.filter (fun p => p < 137) ⊆ (Finset.range 137).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.2, hP p hp.1⟩
  have hsmall : ∏ p ∈ P with p < 137, f p ≤ ∏ p ∈ Finset.range 137 with p.Prime, f p := by
    rw [← Finset.prod_sdiff hsub]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => ?_)
      (Finset.one_le_prod₀ fun p hp => ?_)
    · exact zero_le_one.trans (h1 p (hP p (Finset.mem_filter.1 hp).1))
    · exact h1 p (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2
  have hlarge : ∏ p ∈ P with ¬ p < 137, f p ≤ 2 ^ P.card := by
    calc ∏ p ∈ P with ¬ p < 137, f p ≤ ∏ p ∈ P with ¬ p < 137, (2 : ℝ) :=
          Finset.prod_le_prod₀
            (fun p hp => zero_le_one.trans (h1 p (hP p (Finset.mem_filter.1 hp).1)))
            (fun p hp => inv_one_sub_rpow_sq_le_two (not_lt.1 (Finset.mem_filter.1 hp).2))
      _ = 2 ^ (P.filter (fun p => ¬ p < 137)).card := Finset.prod_const _
      _ ≤ 2 ^ P.card := pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (h1 p (hP p (Finset.mem_filter.1 hp).1)))
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (h1 p (Finset.mem_filter.1 hp).2))

-- The product over `P`: for `h ≥ 1`, `λ > 0`, `log d ≥ λh` and a set `P` of primes with at most
-- `log₂ h + 1` elements, `0 ≤ (log d)⁻¹ ∏_{p ∈ P} (1 - p^{-1/4})^{-2}` and
-- `(log d)⁻¹ ∏_{p ∈ P} (1 - p^{-1/4})^{-2} · λ ≤ 2A`, `A` the product over the primes `p < 137`.
private theorem prod_div_log_le {d lam : ℝ} {h : ℕ} {P : Finset ℕ} (hh : 1 ≤ h) (hlam : 0 < lam)
    (hP : ∀ p ∈ P, p.Prime) (hcard : (P.card : ℝ) ≤ logb 2 h + 1) (hd : lam * h ≤ log d) :
    0 ≤ (log d)⁻¹ * ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ ∧
      (log d)⁻¹ * (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) * lam ≤
        2 * ∏ p ∈ Finset.range 137 with p.Prime, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL : 0 < log d := lt_of_lt_of_le (by positivity) hd
  have hA0 : 0 ≤ ∏ p ∈ Finset.range 137 with p.Prime, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (one_le_inv_one_sub_rpow_sq (Finset.mem_filter.1 hp).2)
  have hX0 : 0 ≤ ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (one_le_inv_one_sub_rpow_sq (hP p hp))
  have h2 : (2 : ℝ) ^ P.card ≤ 2 * h := by
    rw [← rpow_natCast]
    calc (2 : ℝ) ^ (P.card : ℝ) ≤ 2 ^ (logb 2 h + 1) :=
          rpow_le_rpow_of_exponent_le (by norm_num) hcard
      _ = 2 * h := by
          rw [rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num) (by linarith),
            rpow_one]
          ring
  have hX := (prod_inv_one_sub_rpow_sq_le hP).trans (mul_le_mul_of_nonneg_left h2 hA0)
  refine ⟨mul_nonneg (inv_nonneg.2 hL.le) hX0, ?_⟩
  rw [mul_assoc, inv_mul_le_iff₀ hL]
  nlinarith [mul_le_mul_of_nonneg_right hX hlam.le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * ∏ p ∈ Finset.range 137 with p.Prime,
      ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ by positivity)]

-- The sum over `P`: under the same hypotheses,
-- `0 ≤ (log d)⁻¹ ∑_{p ∈ P} p^{-1/2} log p/(1 - p⁻¹)` and that quantity times `λ` is at most `12`.
private theorem sum_div_log_le {d lam : ℝ} {h : ℕ} {P : Finset ℕ} (hh : 1 ≤ h) (hlam : 0 < lam)
    (hP : ∀ p ∈ P, p.Prime) (hcard : (P.card : ℝ) ≤ logb 2 h + 1) (hd : lam * h ≤ log d) :
    0 ≤ (log d)⁻¹ * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ∧
      ((log d)⁻¹ * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹)) * lam ≤
        12 := by
  obtain ⟨h2, h3⟩ := sum_div_log_le_of_mem hh hlam (by norm_num) hcard hd
    fun p hp => rpow_mul_log_div_mem (hP p hp)
  refine ⟨h2, ?_⟩
  have := (le_div_iff₀ hlam).mp h3
  linarith

end MetaMathlibExt.OesterleClosing
