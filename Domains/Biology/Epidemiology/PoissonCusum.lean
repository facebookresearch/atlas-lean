/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.Statistics.SequentialAnalysis
public import MathlibExt.Probability.Statistics.CountCusum

/-!
# Poisson CUSUM with a likelihood-ratio reference value

For Poisson counts with positive means `μ₀ < μ₁`, the log-likelihood-ratio reference value
`k = (μ₁ - μ₀) / (log μ₁ - log μ₀)` lies strictly between the means, the Poisson point-mass
log-ratio at `m` is `m * log (μ₁ / μ₀) - (μ₁ - μ₀)`, Page's likelihood-ratio CUSUM statistic
is `a = log (μ₁ / μ₀)` times the count CUSUM with reference value `k`, and its alarm above
`a * h` is the count-CUSUM alarm above `h`; the EWMA statistic has its usual closed form as
a weighted sum of past counts. Private helpers establish absolute continuity, the log-ratio
formula, the logarithmic-mean bounds, the `llr` formula, the CUSUM scaling identity, and the
alarm-time characterizations.

## Main results

* `Domains.Biology.Epidemiology.PoissonCusum.poissonCusum_likelihoodRatio`: positivity of
  `a = log (μ₁ / μ₀)`, the bounds `μ₀ < k < μ₁`, the Poisson log-ratio formula, mutual absolute
  continuity of the Poisson laws with the `llr` formula, Page's CUSUM as `a` times the count
  CUSUM with matching alarm times, the count-CUSUM alarm characterizations, the EWMA closed
  form, and the EWMA alarm characterizations.

## References

* C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics",
  Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based
  Methods for Epidemic Surveillance", subsection "Statistical process control methods including
  cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods":
  the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and
  the EWMA recursion and alarm. The source does not prove `μ₀ < k < μ₁`, the identity with
  Page's CUSUM, the log-likelihood-ratio formula, mutual absolute continuity or the EWMA
  closed form.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PoissonCusum

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- For `0 < s`, any Poisson law is absolutely continuous with respect to
`poissonMeasure s`. -/
private theorem poisson_ac {r s : ℝ≥0} (hs : 0 < s) :
    poissonMeasure r ≪ poissonMeasure s := by
  refine Measure.AbsolutelyContinuous.mk fun t ht h0 => ?_
  rw [poissonMeasure, Measure.sum_apply _ ht] at h0
  rw [tsum_eq_zero_iff] at h0
  have hempty : t = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hn
    have h1 := h0 n
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht,
      Set.indicator_of_mem hn, Pi.one_apply, mul_one,
      ENNReal.ofReal_eq_zero] at h1
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    have hfac : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hpos : 0 < Real.exp (-(s : ℝ)) * (s : ℝ) ^ n / (Nat.factorial n : ℝ) :=
      div_pos (mul_pos (Real.exp_pos _) (pow_pos hsR n)) hfac
    linarith
  rw [hempty, measure_empty]

/-- For `0 < μ₀` and `μ₀ < μ₁`, the log-ratio of the Poisson point masses at `m` is
`(m : ℝ) * Real.log ((μ₁ : ℝ) / (μ₀ : ℝ)) - ((μ₁ : ℝ) - (μ₀ : ℝ))`. -/
private theorem poisson_log_ratio (μ₀ μ₁ : ℝ≥0) (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ < μ₁)
    (m : ℕ) :
    Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) =
      (m : ℝ) * Real.log ((μ₁ : ℝ) / (μ₀ : ℝ)) - ((μ₁ : ℝ) - (μ₀ : ℝ)) := by
  have h0R : 0 < (μ₀ : ℝ) := by exact_mod_cast hμ₀
  have h1R : 0 < (μ₁ : ℝ) := by exact_mod_cast hμ₀.trans hμ₁
  have e1pos : 0 < Real.exp (-(μ₁ : ℝ)) := Real.exp_pos _
  have e0pos : 0 < Real.exp (-(μ₀ : ℝ)) := Real.exp_pos _
  have p1pos : 0 < (μ₁ : ℝ) ^ m := pow_pos h1R m
  have p0pos : 0 < (μ₀ : ℝ) ^ m := pow_pos h0R m
  have fpos : 0 < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hA : Real.exp (-(μ₁ : ℝ)) * (μ₁ : ℝ) ^ m / (Nat.factorial m : ℝ) ≠ 0 :=
    ne_of_gt (div_pos (mul_pos e1pos p1pos) fpos)
  have hB : Real.exp (-(μ₀ : ℝ)) * (μ₀ : ℝ) ^ m / (Nat.factorial m : ℝ) ≠ 0 :=
    ne_of_gt (div_pos (mul_pos e0pos p0pos) fpos)
  simp only [poissonMeasure_real_singleton]
  rw [Real.log_div hA hB,
    Real.log_div (ne_of_gt (mul_pos e1pos p1pos)) (ne_of_gt fpos),
    Real.log_div (ne_of_gt (mul_pos e0pos p0pos)) (ne_of_gt fpos),
    Real.log_mul (ne_of_gt e1pos) (ne_of_gt p1pos),
    Real.log_mul (ne_of_gt e0pos) (ne_of_gt p0pos),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow,
    Real.log_div h1R.ne' h0R.ne']
  ring

/-- For `0 < μ₀ < μ₁`, `0 < Real.log (μ₁ / μ₀)`. -/
private theorem logmean_a_pos (μ₀ μ₁ : ℝ) (h0 : 0 < μ₀) (hlt : μ₀ < μ₁) :
    0 < Real.log (μ₁ / μ₀) :=
  Real.log_pos ((one_lt_div h0).mpr hlt)

/-- For `0 < μ₀ < μ₁`, the logarithmic mean `(μ₁ - μ₀) / (log μ₁ - log μ₀)` lies strictly
between `μ₀` and `μ₁`. -/
private theorem logmean_bounds (μ₀ μ₁ : ℝ) (h0 : 0 < μ₀) (hlt : μ₀ < μ₁) :
    μ₀ < (μ₁ - μ₀) / (Real.log μ₁ - Real.log μ₀) ∧
    (μ₁ - μ₀) / (Real.log μ₁ - Real.log μ₀) < μ₁ := by
  have h1 : 0 < μ₁ := h0.trans hlt
  have hD : 0 < Real.log μ₁ - Real.log μ₀ :=
    sub_pos.mpr (Real.log_lt_log h0 hlt)
  have hlog : Real.log μ₁ - Real.log μ₀ = Real.log (μ₁ / μ₀) := by
    rw [Real.log_div h1.ne' h0.ne']
  have ht : 1 < μ₁ / μ₀ := (one_lt_div h0).mpr hlt
  have ht0 : 0 < μ₁ / μ₀ := div_pos h1 h0
  have ht1 : μ₁ / μ₀ ≠ 1 := ne_of_gt ht
  have hleft : Real.log (μ₁ / μ₀) < μ₁ / μ₀ - 1 :=
    Real.log_lt_sub_one_of_pos ht0 ht1
  have hinv0 : 0 < (μ₁ / μ₀)⁻¹ := inv_pos.mpr ht0
  have hinv1 : (μ₁ / μ₀)⁻¹ ≠ 1 := fun hcon => ht1 (inv_eq_one.mp hcon)
  have hright : Real.log ((μ₁ / μ₀)⁻¹) < (μ₁ / μ₀)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos hinv0 hinv1
  rw [Real.log_inv] at hright
  constructor
  · rw [lt_div_iff₀ hD, hlog]
    have hmul : μ₀ * Real.log (μ₁ / μ₀) < μ₀ * (μ₁ / μ₀ - 1) :=
      mul_lt_mul_of_pos_left hleft h0
    have heq : μ₀ * (μ₁ / μ₀ - 1) = μ₁ - μ₀ := by
      have h0ne : μ₀ ≠ 0 := ne_of_gt h0
      field_simp
    rwa [heq] at hmul
  · rw [div_lt_iff₀ hD, hlog]
    have h2 : 1 - (μ₁ / μ₀)⁻¹ < Real.log (μ₁ / μ₀) := by linarith
    have hmul : μ₁ * (1 - (μ₁ / μ₀)⁻¹) < μ₁ * Real.log (μ₁ / μ₀) :=
      mul_lt_mul_of_pos_left h2 h1
    have hinv : (μ₁ / μ₀)⁻¹ = μ₀ / μ₁ := inv_div _ _
    rw [hinv] at hmul
    have hcancel : μ₁ * (1 - μ₀ / μ₁) = μ₁ - μ₀ := by
      have h1ne : μ₁ ≠ 0 := ne_of_gt h1
      field_simp
    rwa [hcancel] at hmul

/-- For `0 < μ₀ < μ₁`, `llr` of the `μ₁` Poisson law against the `μ₀` law at `m` equals
the log-ratio of the point masses. -/
private theorem poisson_llr (μ₀ μ₁ : ℝ≥0) (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ < μ₁)
    (m : ℕ) :
    llr (poissonMeasure μ₁) (poissonMeasure μ₀) m =
      Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) := by
  have h0R : 0 < (μ₀ : ℝ) := by exact_mod_cast hμ₀
  have h1R : 0 < (μ₁ : ℝ) := by exact_mod_cast hμ₀.trans hμ₁
  have epos : ∀ (r : ℝ) (_ : 0 < r) (n : ℕ),
      0 < Real.exp (-r) * r ^ n / (Nat.factorial n : ℝ) := by
    intro r hr n
    exact div_pos (mul_pos (Real.exp_pos _) (pow_pos hr n))
      (Nat.cast_pos.mpr (Nat.factorial_pos n))
  set f : ℕ → ENNReal := fun n =>
    ENNReal.ofReal ((Real.exp (-(μ₁ : ℝ)) * (μ₁ : ℝ) ^ n / (Nat.factorial n : ℝ)) /
      (Real.exp (-(μ₀ : ℝ)) * (μ₀ : ℝ) ^ n / (Nat.factorial n : ℝ))) with hf
  have hmeas : Measurable f := Measurable.of_discrete
  have hmul : ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-(μ₀ : ℝ)) * (μ₀ : ℝ) ^ n / (Nat.factorial n : ℝ)) *
        f n =
      ENNReal.ofReal (Real.exp (-(μ₁ : ℝ)) * (μ₁ : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    simp only [hf]
    rw [← ENNReal.ofReal_mul (le_of_lt (epos _ h0R n))]
    congr 1
    exact mul_div_cancel₀ _ (ne_of_gt (epos _ h0R n))
  have hwith : poissonMeasure μ₁ = (poissonMeasure μ₀).withDensity f := by
    ext s hs
    unfold poissonMeasure
    rw [withDensity_sum, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    apply tsum_congr fun n => ?_
    rw [withDensity_smul_measure, dirac_withDensity]
    simp only [smul_apply, smul_eq_mul]
    rw [← mul_assoc, hmul n]
  have hrn : (poissonMeasure μ₁).rnDeriv (poissonMeasure μ₀)
      =ᵐ[poissonMeasure μ₀] f := by
    rw [hwith]
    exact Measure.rnDeriv_withDensity _ hmeas
  have hpt : (poissonMeasure μ₁).rnDeriv (poissonMeasure μ₀) m = f m := by
    by_contra hne
    have hmem : {x | (poissonMeasure μ₁).rnDeriv (poissonMeasure μ₀) x = f x} ∈
        ae (poissonMeasure μ₀) := hrn
    rw [mem_ae_iff] at hmem
    have hsub : {m} ⊆
        {x | (poissonMeasure μ₁).rnDeriv (poissonMeasure μ₀) x = f x}ᶜ := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      simp [hx, hne]
    have hle : poissonMeasure μ₀ {m} ≤
        poissonMeasure μ₀
          {x | (poissonMeasure μ₁).rnDeriv (poissonMeasure μ₀) x = f x}ᶜ :=
      measure_mono hsub
    rw [hmem] at hle
    have hpos : poissonMeasure μ₀ {m} ≠ 0 := by
      rw [poissonMeasure_singleton, ne_eq, ENNReal.ofReal_eq_zero]
      exact not_le.mpr (epos _ h0R m)
    exact hpos (le_antisymm hle zero_le)
  simp only [llr_def]
  rw [hpt]
  simp only [hf]
  have hnonneg : 0 ≤ (Real.exp (-(μ₁ : ℝ)) * (μ₁ : ℝ) ^ m / (Nat.factorial m : ℝ)) /
      (Real.exp (-(μ₀ : ℝ)) * (μ₀ : ℝ) ^ m / (Nat.factorial m : ℝ)) :=
    le_of_lt (div_pos (epos _ h1R m) (epos _ h0R m))
  rw [ENNReal.toReal_ofReal hnonneg]
  simp only [poissonMeasure_real_singleton]

/-- If `0 < a`, `a * k = d` and every `llr` value is `(m : ℝ) * a - d`, Page's CUSUM is
`a` times the count CUSUM with reference value `k`. -/
private theorem pageCusum_eq_mul_countCusum {P₀ P₁ : Measure ℕ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a k d : ℝ) (ha0 : 0 < a) (hak : a * k = d)
    (hllr : ∀ m : ℕ, llr P₁ P₀ m = (m : ℝ) * a - d)
    (y : ℕ → ℕ) (n : ℕ) :
    pageCusum P₀ P₁ h₁₀ h₀₁ n y = a * countCusum k n y := by
  induction n with
  | zero => simp [pageCusum, countCusum]
  | succ n ih =>
    simp only [pageCusum, countCusum, ih]
    have hllrn : llr P₁ P₀ (y n) = a * ((y n : ℝ) - k) := by
      rw [hllr (y n), mul_sub, hak, mul_comm ((y n : ℝ)) a]
    rw [hllrn]
    have harg : a * countCusum k n y + a * ((y n : ℝ) - k) =
        a * (countCusum k n y + (y n : ℝ) - k) := by ring
    rw [harg, mul_max_of_nonneg _ _ (le_of_lt ha0), mul_zero, max_comm]

/-- If Page's CUSUM is pointwise `a` times the count CUSUM with `0 < a`, its alarm time
above `a * h` equals the count-CUSUM alarm time above `h`. -/
private theorem hittingAfter_pageCusum_eq {P₀ P₁ : Measure ℕ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a k h : ℝ) (ha0 : 0 < a)
    (heq : ∀ (y : ℕ → ℕ) (n : ℕ),
      pageCusum P₀ P₁ h₁₀ h₀₁ n y = a * countCusum k n y)
    (y : ℕ → ℕ) :
    hittingAfter (pageCusum P₀ P₁ h₁₀ h₀₁) (Set.Ioi (a * h)) 1 y =
      hittingAfter (countCusum k) (Set.Ioi h) 1 y := by
  have hmem : ∀ n : ℕ, (pageCusum P₀ P₁ h₁₀ h₀₁ n y ∈ Set.Ioi (a * h) ↔
      countCusum k n y ∈ Set.Ioi h) := by
    intro n
    simp only [Set.mem_Ioi, heq y n]
    constructor
    · intro hlt
      exact lt_of_mul_lt_mul_left hlt (le_of_lt ha0)
    · intro hlt
      exact mul_lt_mul_of_pos_left hlt ha0
  have hpred : ∀ j : ℕ,
      (1 ≤ j ∧ pageCusum P₀ P₁ h₁₀ h₀₁ j y ∈ Set.Ioi (a * h)) ↔
      (1 ≤ j ∧ countCusum k j y ∈ Set.Ioi h) :=
    fun j => and_congr Iff.rfl (hmem j)
  have hex : (∃ j, 1 ≤ j ∧ pageCusum P₀ P₁ h₁₀ h₀₁ j y ∈ Set.Ioi (a * h)) ↔
      (∃ j, 1 ≤ j ∧ countCusum k j y ∈ Set.Ioi h) :=
    exists_congr hpred
  have hset : {i : ℕ | 1 ≤ i ∧ pageCusum P₀ P₁ h₁₀ h₀₁ i y ∈ Set.Ioi (a * h)} =
      {i : ℕ | 1 ≤ i ∧ countCusum k i y ∈ Set.Ioi h} :=
    Set.ext fun j => hpred j
  simp only [hittingAfter]
  rw [hex, hset]

/-- A hitting time above `h` after time `1` equals `n` iff `1 ≤ n`, the statistic exceeds
`h` at `n`, and is at most `h` at every time `j` with `1 ≤ j < n`. -/
private theorem hittingAfter_coe_iff_Ioi {u : ℕ → (ℕ → ℕ) → ℝ} {h : ℝ}
    {y : ℕ → ℕ} {n : ℕ} :
    hittingAfter u (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
      1 ≤ n ∧ h < u n y ∧ ∀ j : ℕ, 1 ≤ j → j < n → u j y ≤ h := by
  constructor
  · intro heq
    have h1 : (1 : WithTop ℕ) ≤ hittingAfter u (Set.Ioi h) 1 y := le_hittingAfter y
    rw [heq] at h1
    have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp h1
    have hmin : ∀ j : ℕ, 1 ≤ j → j < n → u j y ≤ h := by
      intro j hj1 hjlt
      by_contra hcon
      have hlt : h < u j y := not_le.mp hcon
      have hle : hittingAfter u (Set.Ioi h) 1 y ≤ (j : WithTop ℕ) :=
        hittingAfter_le_of_mem hj1 hlt
      rw [heq] at hle
      have hnj : n ≤ j := WithTop.coe_le_coe.mp hle
      omega
    have hmem : h < u n y := by
      have hle' : hittingAfter u (Set.Ioi h) 1 y ≤ (n : WithTop ℕ) := le_of_eq heq
      obtain ⟨j, ⟨hj1, hjn⟩, hjs⟩ := (hittingAfter_le_iff (i := n)).mp hle'
      have hjn' : j = n := by
        by_contra hne
        have hjlt : j < n := lt_of_le_of_ne hjn hne
        exact (not_le_of_gt hjs) (hmin j hj1 hjlt)
      subst hjn'
      exact hjs
    exact ⟨hn1, hmem, hmin⟩
  · rintro ⟨hn1, hmem, hmin⟩
    apply le_antisymm
    · exact hittingAfter_le_of_mem hn1 hmem
    · by_contra hcon
      have hlt : hittingAfter u (Set.Ioi h) 1 y < (n : WithTop ℕ) := not_le.mp hcon
      have hcon' := (hittingAfter_lt_iff (i := n)).mp hlt
      simp only [Set.mem_Ico] at hcon'
      obtain ⟨j, ⟨hj1, hjlt⟩, hjs⟩ := hcon'
      exact (not_le_of_gt hjs) (hmin j hj1 hjlt)

/-- A hitting time above `h` after time `1` is `⊤` iff the statistic is at most `h` at
every time `n ≥ 1`. -/
private theorem hittingAfter_top_iff_Ioi {u : ℕ → (ℕ → ℕ) → ℝ} {h : ℝ}
    {y : ℕ → ℕ} :
    hittingAfter u (Set.Ioi h) 1 y = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → u n y ≤ h := by
  rw [hittingAfter_eq_top_iff]
  constructor
  · intro hall n hn1
    exact not_lt.mp (hall n hn1)
  · intro hall j hj1
    exact not_lt.mpr (hall j hj1)

/-- The EWMA statistic is the weighted sum
`∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n - 1 - i) * (y i : ℝ)`. -/
private theorem ewma_closed_form (γ : ℝ) (y : ℕ → ℕ) (n : ℕ) :
    ewma γ n y =
      ∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n - 1 - i) * (y i : ℝ) := by
  induction n with
  | zero => simp [ewma]
  | succ n ih =>
    simp only [ewma, ih]
    rw [Finset.sum_range_succ]
    have hexp0 : n + 1 - 1 - n = 0 := by omega
    rw [hexp0, pow_zero, mul_one]
    have hsum : (∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n + 1 - 1 - i) * (y i : ℝ)) =
        (1 - γ) * (∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n - 1 - i) * (y i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hexp : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsum]
    ring

set_option linter.unusedVariables false in
/-- For Poisson counts with positive means `μ₀ < μ₁`, write `a = log (μ₁ / μ₀)` and
`k = (μ₁ - μ₀) / (log μ₁ - log μ₀)`, and let `h > 0` and `0 < γ ≤ 1`. Then `0 < a`,
`μ₀ < k < μ₁`, and for every count `m` the log-ratio of the Poisson point masses at `m` is
`m * a - (μ₁ - μ₀)`. The Poisson laws are mutually absolutely continuous, `llr` of the `μ₁` law
against the `μ₀` law at `m` equals that log-ratio, Page's likelihood-ratio CUSUM `pageCusum` is
`a` times `countCusum k`, and its first time `n ≥ 1` strictly above `a * h` is the first time
`n ≥ 1` with `countCusum k` strictly above `h`. The count-CUSUM alarm time is the first `n ≥ 1`
with `countCusum k n y > h`, or `⊤` if there is none. The EWMA has the closed form
`ewma γ n y = ∑_{i < n} γ (1 - γ)^(n - 1 - i) y i`, and its alarm time is the first `n ≥ 1`
with `ewma γ n y > h`, or `⊤` if there is none.

Source: C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics",
Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based
Methods for Epidemic Surveillance", subsection "Statistical process control methods including
cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods":
the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and
the EWMA recursion and alarm. The source does not prove `μ₀ < k < μ₁`, the identity with Page's
CUSUM, the log-likelihood-ratio formula, mutual absolute continuity or the EWMA closed form. -/
public theorem poissonCusum_likelihoodRatio (μ₀ μ₁ : ℝ≥0)
    (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ < μ₁) (h γ : ℝ) (hh : 0 < h)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let a := Real.log ((μ₁ : ℝ) / (μ₀ : ℝ))
    let k := ((μ₁ : ℝ) - (μ₀ : ℝ)) / (Real.log (μ₁ : ℝ) - Real.log (μ₀ : ℝ))
    0 < a ∧
    (μ₀ : ℝ) < k ∧ k < (μ₁ : ℝ) ∧
    (∀ m : ℕ,
      Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) =
        (m : ℝ) * a - ((μ₁ : ℝ) - (μ₀ : ℝ))) ∧
    (∃ (h₁₀ : poissonMeasure μ₁ ≪ poissonMeasure μ₀)
        (h₀₁ : poissonMeasure μ₀ ≪ poissonMeasure μ₁),
      (∀ m : ℕ, llr (poissonMeasure μ₁) (poissonMeasure μ₀) m =
        Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m})) ∧
      (∀ (y : ℕ → ℕ) (n : ℕ),
        pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁ n y =
          a * countCusum k n y) ∧
      (∀ y : ℕ → ℕ,
        hittingAfter (pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁)
            (Set.Ioi (a * h)) 1 y =
          hittingAfter (countCusum k) (Set.Ioi h) 1 y)) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      hittingAfter (countCusum k) (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
        1 ≤ n ∧ h < countCusum k n y ∧
          ∀ j : ℕ, 1 ≤ j → j < n → countCusum k j y ≤ h) ∧
    (∀ y : ℕ → ℕ,
      hittingAfter (countCusum k) (Set.Ioi h) 1 y = ⊤ ↔
        ∀ n : ℕ, 1 ≤ n → countCusum k n y ≤ h) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      ewma γ n y =
        ∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n - 1 - i) * (y i : ℝ)) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      hittingAfter (ewma γ) (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
        1 ≤ n ∧ h < ewma γ n y ∧
          ∀ j : ℕ, 1 ≤ j → j < n → ewma γ j y ≤ h) ∧
    (∀ y : ℕ → ℕ,
      hittingAfter (ewma γ) (Set.Ioi h) 1 y = ⊤ ↔
        ∀ n : ℕ, 1 ≤ n → ewma γ n y ≤ h) := by
  intro a k
  have h0R : 0 < (μ₀ : ℝ) := by exact_mod_cast hμ₀
  have h1R : 0 < (μ₁ : ℝ) := by exact_mod_cast hμ₀.trans hμ₁
  have hltR : (μ₀ : ℝ) < (μ₁ : ℝ) := by exact_mod_cast hμ₁
  have ha0 : 0 < a := logmean_a_pos _ _ h0R hltR
  have hk := logmean_bounds _ _ h0R hltR
  have h10 : poissonMeasure μ₁ ≪ poissonMeasure μ₀ := poisson_ac hμ₀
  have h01 : poissonMeasure μ₀ ≪ poissonMeasure μ₁ := poisson_ac (hμ₀.trans hμ₁)
  have hllr : ∀ m : ℕ, llr (poissonMeasure μ₁) (poissonMeasure μ₀) m =
      Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) :=
    fun m => poisson_llr μ₀ μ₁ hμ₀ hμ₁ m
  have hlog : ∀ m : ℕ, Real.log ((poissonMeasure μ₁).real {m} /
      (poissonMeasure μ₀).real {m}) = (m : ℝ) * a - ((μ₁ : ℝ) - (μ₀ : ℝ)) :=
    fun m => poisson_log_ratio μ₀ μ₁ hμ₀ hμ₁ m
  have hllr' : ∀ m : ℕ, llr (poissonMeasure μ₁) (poissonMeasure μ₀) m =
      (m : ℝ) * a - ((μ₁ : ℝ) - (μ₀ : ℝ)) := by
    intro m
    rw [hllr m]
    exact hlog m
  have hak : a * k = (μ₁ : ℝ) - (μ₀ : ℝ) := by
    change Real.log ((μ₁ : ℝ) / (μ₀ : ℝ)) *
      (((μ₁ : ℝ) - (μ₀ : ℝ)) / (Real.log (μ₁ : ℝ) - Real.log (μ₀ : ℝ))) =
      (μ₁ : ℝ) - (μ₀ : ℝ)
    have hD : Real.log (μ₁ : ℝ) - Real.log (μ₀ : ℝ) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.log_lt_log h0R hltR))
    have haD : Real.log ((μ₁ : ℝ) / (μ₀ : ℝ)) =
        Real.log (μ₁ : ℝ) - Real.log (μ₀ : ℝ) :=
      Real.log_div h1R.ne' h0R.ne'
    rw [haD]
    exact mul_div_cancel₀ _ hD
  have hpage : ∀ (y : ℕ → ℕ) (n : ℕ),
      pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h10 h01 n y =
        a * countCusum k n y :=
    fun y n => pageCusum_eq_mul_countCusum h10 h01 a k _ ha0 hak hllr' y n
  have hhit : ∀ y : ℕ → ℕ,
      hittingAfter (pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h10 h01)
        (Set.Ioi (a * h)) 1 y =
        hittingAfter (countCusum k) (Set.Ioi h) 1 y :=
    fun y => hittingAfter_pageCusum_eq h10 h01 a k h ha0 hpage y
  refine ⟨ha0, hk.1, hk.2, hlog, ⟨h10, h01, hllr, hpage, hhit⟩,
    fun y n => hittingAfter_coe_iff_Ioi,
    fun y => hittingAfter_top_iff_Ioi,
    fun y n => ewma_closed_form γ y n,
    fun y n => hittingAfter_coe_iff_Ioi,
    fun y => hittingAfter_top_iff_Ioi⟩

end Domains.Biology.Epidemiology.PoissonCusum
