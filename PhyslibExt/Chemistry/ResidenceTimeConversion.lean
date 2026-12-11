/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Kinetics.RateLaws

/-!
# Conversion from a residence-time distribution

This module proves `MathlibExt.Chemistry.residenceTimeConversion_segregation`. Let `P` be a
probability law on residence times with `0 ≤ t` almost surely, let `c₀ > 0` be the common inlet
concentration, and let the batch conversion `X_b` be almost-everywhere measurable with
`0 ≤ X_b ≤ 1` almost surely. Under the segregation model with common batch kinetics
(`hsegregation`: the outlet concentration `c_out` is `∫ t in Ici 0, c₀ * (1 - X_b t) ∂P`), the
outlet conversion `X_out = 1 - c_out / c₀` is the mean of the batch conversions over `P`. The
module also proves the first-order exponential special case and finite convex mixing
independence for `Chemistry.Kinetics.firstOrderSol`.

## i. Overview

Under these hypotheses, the outlet conversion is the mean of the batch conversions over the
residence-time law. For a rate `0 ≤ k` and a batch concentration `c_b` with
`c_b' = -k * c_b` for `t ≥ 0`, `c_b 0 = c₀`, and `c_b t = c₀ * (1 - X_b t)` for `P`-almost every
`t`, the survival fraction is the mean exponential. Finite convex mixing commutes with
first-order evolution.

## ii. Key results

- `MathlibExt.Chemistry.residenceTimeConversion_segregation`: given `0 ≤ t` `P`-almost surely,
  `c₀ > 0`, `X_b` almost-everywhere measurable with `0 ≤ X_b ≤ 1` almost surely,
  `hsegregation`, and `X_out = 1 - c_out / c₀`, the outlet conversion equals
  `∫ t in Ici 0, X_b t ∂P`. For `0 ≤ k` and a batch concentration `c_b` as above,
  `1 - X_out = ∫ t in Ici 0, exp (-k t) ∂P` (hence `X_out = 0` at `k = 0`). For nonnegative
  weights summing to one, nonnegative concentrations and `0 ≤ s ≤ t`, mixing at age `s` commutes
  with first-order evolution to age `t`.

## iii. Table of contents

- The segregation conversion theorem.

## iv. References

- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Chapter 17,
  §§17.1.2 and 17.2.1, especially Eq. (17-2) and the first-order case,
  https://websites.umich.edu/~elements/5e/17chap/Fogler_Web_Ch17.pdf.
-/

public section

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace MathlibExt.Chemistry

/-- **Conversion from a residence-time distribution.** For steady flow at constant density,
with eventual exit and common inlet concentration `c₀ > 0`, let `P` be the outlet-flow-weighted
probability law on nonnegative residence times, as in `exitAgeDistribution_steadyFlow`.
Segregation and common batch kinetics are expressed by `hsegregation`: the outlet concentration
is the flow-weighted mean of the exiting element concentrations `c₀ * (1 - X_b t)`.
With `X_out = 1 - c_out / c₀`, the conversion is `∫ t in Ici 0, X_b t ∂P`.
Almost-everywhere measurability and bounds `0 ≤ X_b ≤ 1` suffice; no density or finite mean
residence time is required, so atoms are allowed.

For constant first-order loss `k ≥ 0`, a batch concentration `c_b` satisfying
`c_b' = -k * c_b`, `c_b 0 = c₀`, and the same exiting element concentrations has
`1 - X_out = ∫ t in Ici 0, Real.exp (-k * t) ∂P`; at `k = 0`, `X_out = 0`.
Here `Chemistry.Kinetics.firstOrderSol` is the integrated law, whose uniqueness is supplied by
`Chemistry.Kinetics.firstOrderSol_unique`.
Linear mixing independence is expressed for a finite convex mixture: evolving concentrations
`a i` to age `s`, mixing with weights `w i`, and evolving to age `t ≥ s` gives the same
concentration as evolving each to age `t` and then mixing. The general conversion formula
assumes segregation; no claim about unspecified nonlinear mixing models is made.

Source: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Chapter 17,
§§17.1.2 and 17.2.1, especially Eq. (17-2) and the first-order case,
https://websites.umich.edu/~elements/5e/17chap/Fogler_Web_Ch17.pdf. -/
public theorem residenceTimeConversion_segregation
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP_nonneg : ∀ᵐ t ∂P, 0 ≤ t)
    (c₀ c_out X_out : ℝ) (hc₀ : 0 < c₀)
    (X_b : ℝ → ℝ)
    (hX_measurable : AEMeasurable X_b P)
    (hX_bounds : ∀ᵐ t ∂P, X_b t ∈ Icc (0 : ℝ) 1)
    (hsegregation : c_out = ∫ t in Ici (0 : ℝ), c₀ * (1 - X_b t) ∂P)
    (hconversion : X_out = 1 - c_out / c₀) :
    X_out = (∫ t in Ici (0 : ℝ), X_b t ∂P) ∧
      (∀ (k : ℝ), 0 ≤ k →
        (∀ (c_b : ℝ → ℝ),
          (∀ t : ℝ, 0 ≤ t → HasDerivAt c_b (-k * c_b t) t) →
          c_b 0 = c₀ →
          (∀ᵐ t ∂P, c_b t = c₀ * (1 - X_b t)) →
          (1 - X_out = ∫ t in Ici (0 : ℝ), Real.exp (-k * t) ∂P) ∧
            (k = 0 → X_out = 0)) ∧
        (∀ (n : ℕ) (w a : Fin n → ℝ) (s t : ℝ),
          (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, 0 ≤ a i) →
          0 ≤ s → s ≤ t →
          Chemistry.Kinetics.firstOrderSol
              (∑ i, w i * Chemistry.Kinetics.firstOrderSol (a i) k s) k (t - s) =
            ∑ i, w i * Chemistry.Kinetics.firstOrderSol (a i) k t)) := by
  have hPIci : P (Ici (0 : ℝ)) = 1 := by
    have hcompl : P (Ici (0 : ℝ))ᶜ = 0 := by
      rw [← mem_ae_iff]
      filter_upwards [hP_nonneg] with t ht
      exact ht
    exact (prob_compl_eq_zero_iff measurableSet_Ici).mp hcompl
  have hPreal : P.real (Ici (0 : ℝ)) = 1 := by
    unfold Measure.real
    rw [hPIci]
    exact ENNReal.toReal_one
  have hInt_one : (∫ t in Ici (0 : ℝ), (1 : ℝ) ∂P) = 1 := by
    rw [integral_const, measureReal_restrict_apply_univ, hPreal, smul_eq_mul, mul_one]
  have hX_int : Integrable X_b (P.restrict (Ici (0 : ℝ))) := by
    apply Integrable.of_mem_Icc 0 1 hX_measurable.restrict
    exact ae_restrict_of_ae hX_bounds
  have h1_int : Integrable (fun _ : ℝ => (1 : ℝ)) (P.restrict (Ici (0 : ℝ))) :=
    integrable_const 1
  have hsub : (∫ t in Ici (0 : ℝ), ((1 : ℝ) - X_b t) ∂P)
      = 1 - ∫ t in Ici (0 : ℝ), X_b t ∂P := by
    rw [integral_sub h1_int hX_int, hInt_one]
  have hcout : c_out = c₀ * (1 - ∫ t in Ici (0 : ℝ), X_b t ∂P) := by
    rw [hsegregation, integral_const_mul, hsub]
  have hc₀ne : c₀ ≠ 0 := ne_of_gt hc₀
  have hmain : X_out = ∫ t in Ici (0 : ℝ), X_b t ∂P := by
    rw [hconversion, hcout]
    field_simp
    ring
  refine ⟨hmain, fun k hk => ⟨?_, ?_⟩⟩
  · intro c_b hderiv hc_b0 hae
    have hsol : ∀ t : ℝ, 0 ≤ t → c_b t = c₀ * Real.exp (-k * t) := by
      intro t ht
      simpa [Chemistry.Kinetics.firstOrderSol] using
        Chemistry.Kinetics.firstOrderSol_unique c₀ k c_b hderiv hc_b0 t ht
    have hae2 : ∀ᵐ t ∂P, X_b t = 1 - Real.exp (-k * t) := by
      filter_upwards [hP_nonneg, hae] with t ht0 hcb
      have h := hsol t ht0
      have h2 : c₀ * (1 - X_b t) = c₀ * Real.exp (-k * t) := by
        rw [← hcb, h]
      have hcan : (1 : ℝ) - X_b t = Real.exp (-k * t) :=
        mul_left_cancel₀ hc₀ne h2
      linarith
    have hexp_meas : AEMeasurable (fun t : ℝ => Real.exp (-k * t)) P :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).aemeasurable
    have hexp_mem : ∀ᵐ t ∂(P.restrict (Ici (0 : ℝ))),
        Real.exp (-k * t) ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht0 : (0 : ℝ) ≤ t := ht
      have hkt : (0 : ℝ) ≤ k * t := mul_nonneg hk ht0
      constructor
      · exact Real.exp_nonneg _
      · apply Real.exp_le_one_iff.mpr
        linarith
    have hexp_int : Integrable (fun t : ℝ => Real.exp (-k * t))
        (P.restrict (Ici (0 : ℝ))) :=
      Integrable.of_mem_Icc 0 1 hexp_meas.restrict hexp_mem
    have hX_eq : (∫ t in Ici (0 : ℝ), X_b t ∂P)
        = ∫ t in Ici (0 : ℝ), ((1 : ℝ) - Real.exp (-k * t)) ∂P :=
      integral_congr_ae (ae_restrict_of_ae hae2)
    have hexp_sub : (∫ t in Ici (0 : ℝ), ((1 : ℝ) - Real.exp (-k * t)) ∂P)
        = 1 - ∫ t in Ici (0 : ℝ), Real.exp (-k * t) ∂P := by
      rw [integral_sub h1_int hexp_int, hInt_one]
    have hfirst : (1 : ℝ) - X_out = ∫ t in Ici (0 : ℝ), Real.exp (-k * t) ∂P := by
      rw [hmain, hX_eq, hexp_sub]
      ring
    refine ⟨hfirst, fun hk0 => ?_⟩
    subst hk0
    have hfun : (fun t : ℝ => Real.exp (-(0 : ℝ) * t)) = fun _ => (1 : ℝ) := by
      funext t
      simp
    have hInt_exp1 : (∫ t in Ici (0 : ℝ), Real.exp (-(0 : ℝ) * t) ∂P) = 1 := by
      rw [hfun]
      exact hInt_one
    rw [hInt_exp1] at hfirst
    linarith
  · intro n w a s t _hw0 _hw1 _ha0 _hs0 _hst
    simp only [Chemistry.Kinetics.firstOrderSol]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hexp : Real.exp (-k * s) * Real.exp (-k * (t - s)) = Real.exp (-k * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hrw : w i * (a i * Real.exp (-k * s)) * Real.exp (-k * (t - s))
        = (w i * a i) * (Real.exp (-k * s) * Real.exp (-k * (t - s))) := by
      ring
    rw [hrw, hexp]
    ring

end MathlibExt.Chemistry
