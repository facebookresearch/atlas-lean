/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# The Bretagnolle–Huber inequality

For probability measures `P` and `Q` on a measurable space and a measurable set `A`,
`inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl` proves
`P(A) + Q(Aᶜ) ≥ ½ exp(-D(P ‖ Q))`, where `D` is the relative entropy (`klDiv`) and
`exp(-∞) = 0`.

The proof is that of Lattimore and Szepesvári: with densities `p` and `q` of `P` and `Q`
with respect to `P + Q`, `P(A) + Q(Aᶜ) ≥ ∫ min(p, q) ≥ ½ (∫ √(pq))²` by the Cauchy–Schwarz
inequality, and `∫ √(pq) ≥ exp(-D(P ‖ Q) / 2)`. The last bound integrates `e^y ≥ 1 + y`
instead of applying Jensen's inequality.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (free
  online edition, <https://tor-lattimore.com/downloads/book/book.pdf>), Theorem 14.2 (p. 190) and
  its proof (pp. 190–191).
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Bretagnolle–Huber inequality.** Let `P` and `Q` be probability measures on a measurable
space `(Ω, 𝓕)` and let `A ∈ 𝓕`. Then `P(A) + Q(Ω \ A) ≥ ½ exp(-D(P ‖ Q))`, where
`D(P ‖ Q) ∈ [0, ∞]` is the relative entropy of `P` with respect to `Q` (`klDiv`) and
`exp(-∞) = 0` (`EReal.exp`); both sides are real numbers in `[0, 2]`, and the inequality is
stated in `[0, ∞]`. -/
theorem inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A) :
    2⁻¹ * EReal.exp (-(klDiv P Q : EReal)) ≤ P A + Q Aᶜ := by
  by_cases hD : klDiv P Q = ∞
  · simp [hD]
  obtain ⟨hPQ, hint⟩ := klDiv_ne_top_iff.mp hD
  -- Densities `p` and `q` of `P` and `Q` with respect to `P + Q`.
  set p := P.rnDeriv (P + Q)
  set q := Q.rnDeriv (P + Q)
  have hPρ : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQρ : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hp : Measurable p := Measure.measurable_rnDeriv _ _
  have hq : Measurable q := Measure.measurable_rnDeriv _ _
  have hPset : ∀ B, MeasurableSet B →
      P B = ∫⁻ x, p x * B.indicator (fun _ ↦ 1) x ∂(P + Q) := fun B hB ↦ by
    rw [lintegral_rnDeriv_mul hPρ (measurable_const.indicator hB).aemeasurable,
      lintegral_indicator_const hB, one_mul]
  have hQset : ∀ B, MeasurableSet B →
      Q B = ∫⁻ x, q x * B.indicator (fun _ ↦ 1) x ∂(P + Q) := fun B hB ↦ by
    rw [lintegral_rnDeriv_mul hQρ (measurable_const.indicator hB).aemeasurable,
      lintegral_indicator_const hB, one_mul]
  have hp_one : ∫⁻ x, p x ∂(P + Q) = 1 := by
    simpa [measure_univ] using (hPset Set.univ MeasurableSet.univ).symm
  have hq_one : ∫⁻ x, q x ∂(P + Q) = 1 := by
    simpa [measure_univ] using (hQset Set.univ MeasurableSet.univ).symm
  -- Overlap: `P(A) + Q(Aᶜ) ≥ ∫ min(p, q)`.
  have h_overlap : ∫⁻ x, min (p x) (q x) ∂(P + Q) ≤ P A + Q Aᶜ := by
    rw [hPset A hA, hQset Aᶜ hA.compl]
    have hm : Measurable fun x ↦ min (p x) (q x) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
      (hp.min hq).mul (measurable_const.indicator hA)
    calc ∫⁻ x, min (p x) (q x) ∂(P + Q)
        = ∫⁻ x, (min (p x) (q x) * A.indicator (fun _ ↦ 1) x
          + min (p x) (q x) * Aᶜ.indicator (fun _ ↦ 1) x) ∂(P + Q) := by
          congr 1
          ext x
          by_cases hx : x ∈ A <;> simp [hx]
      _ = ∫⁻ x, min (p x) (q x) * A.indicator (fun _ ↦ 1) x ∂(P + Q)
          + ∫⁻ x, min (p x) (q x) * Aᶜ.indicator (fun _ ↦ 1) x ∂(P + Q) :=
          lintegral_add_left hm _
      _ ≤ _ := add_le_add (lintegral_mono fun x ↦ by gcongr; exact min_le_left _ _)
          (lintegral_mono fun x ↦ by gcongr; exact min_le_right _ _)
  -- Cauchy–Schwarz, from Hölder's inequality with exponents `2` and `2`.
  have holder : ∀ f g : Ω → ℝ≥0∞, Measurable f → Measurable g →
      ∫⁻ x, (f x * g x) ^ (1 / 2 : ℝ) ∂(P + Q) ≤
        (∫⁻ x, f x ∂(P + Q)) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂(P + Q)) ^ (1 / 2 : ℝ) := by
    intro f g hf hg
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P + Q) Real.HolderConjugate.two_two
      (hf.pow_const (1 / 2 : ℝ)).aemeasurable (hg.pow_const (1 / 2 : ℝ)).aemeasurable
    have e1 : ∀ x, (f x * g x) ^ (1 / 2 : ℝ) =
        ((fun x ↦ f x ^ (1 / 2 : ℝ)) * fun x ↦ g x ^ (1 / 2 : ℝ)) x := fun x ↦
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    have e2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a ↦ by
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [e2] at h
    simpa only [e1] using h
  have sq_rpow_half : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hmax : ∫⁻ x, max (p x) (q x) ∂(P + Q) ≤ 2 := by
    calc ∫⁻ x, max (p x) (q x) ∂(P + Q) ≤ ∫⁻ x, p x + q x ∂(P + Q) :=
          lintegral_mono fun x ↦ max_le le_self_add le_add_self
      _ = 2 := by rw [lintegral_add_left hp, hp_one, hq_one]; norm_num
  have hcs : (∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂(P + Q)) ^ 2 ≤
      2 * ∫⁻ x, min (p x) (q x) ∂(P + Q) := by
    have h := holder (fun x ↦ min (p x) (q x)) (fun x ↦ max (p x) (q x)) (hp.min hq)
      (hp.max hq)
    simp only [min_mul_max] at h
    calc (∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂(P + Q)) ^ 2
        ≤ ((∫⁻ x, min (p x) (q x) ∂(P + Q)) ^ (1 / 2 : ℝ) *
            (∫⁻ x, max (p x) (q x) ∂(P + Q)) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = (∫⁻ x, min (p x) (q x) ∂(P + Q)) * ∫⁻ x, max (p x) (q x) ∂(P + Q) := by
          rw [mul_pow, sq_rpow_half, sq_rpow_half]
      _ ≤ (∫⁻ x, min (p x) (q x) ∂(P + Q)) * 2 := by gcongr
      _ = 2 * ∫⁻ x, min (p x) (q x) ∂(P + Q) := mul_comm _ _
  have hcs1 : ∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂(P + Q) ≤ 1 := by
    simpa [hp_one, hq_one] using holder p q hp hq
  -- The divergence, through the log-likelihood ratio `ℓ` and `X = -ℓ / 2`.
  have hD_eq : (klDiv P Q).toReal = ∫ x, llr P Q x ∂P :=
    toReal_klDiv_of_measure_eq hPQ (by simp)
  set X : Ω → ℝ := fun x ↦ -(1 / 2) * llr P Q x with hX_def
  have hX_meas : Measurable X := (measurable_llr P Q).const_mul _
  have hX_int : Integrable X P := hint.const_mul _
  have h_ae : ∀ᵐ x ∂(P + Q), p x * ENNReal.ofReal (exp (X x)) ≤ (p x * q x) ^ (1 / 2 : ℝ) := by
    have h1 : ∀ᵐ x ∂Q, P.rnDeriv Q x = p x / q x := Measure.rnDeriv_eq_div_rnDeriv_add P Q
    have h1' : ∀ᵐ x ∂(P + Q), P.rnDeriv Q x = p x / q x :=
      ae_add_measure_iff.mpr ⟨hPQ.ae_le h1, h1⟩
    have h4q : ∀ᵐ x ∂Q, 0 < q x := Measure.rnDeriv_pos hQρ
    have h4 : ∀ᵐ x ∂(P + Q), 0 < q x := ae_add_measure_iff.mpr ⟨hPQ.ae_le h4q, h4q⟩
    filter_upwards [h1', Measure.rnDeriv_lt_top P (P + Q), Measure.rnDeriv_lt_top Q (P + Q), h4]
      with x hx1 hx2 hx3 hx4
    rcases eq_or_ne (p x) 0 with h0 | h0
    · simp [h0]
    have ha : 0 < (p x).toReal := ENNReal.toReal_pos h0 hx2.ne
    have hb : 0 < (q x).toReal := ENNReal.toReal_pos hx4.ne' hx3.ne
    have hX : X x = -(1 / 2) * log ((p x).toReal / (q x).toReal) := by
      simp only [hX_def, llr_def, hx1, ENNReal.toReal_div]
    have key : (p x).toReal * exp (-(1 / 2) * log ((p x).toReal / (q x).toReal)) =
        ((p x).toReal * (q x).toReal) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (mul_pos ha hb), Real.log_mul ha.ne' hb.ne',
        Real.log_div ha.ne' hb.ne', ← Real.exp_log ha, ← Real.exp_add, Real.log_exp]
      congr 1
      ring
    have hp' : p x ≠ ∞ := hx2.ne
    have hq' : q x ≠ ∞ := hx3.ne
    refine le_of_eq ?_
    calc p x * ENNReal.ofReal (exp (X x))
        = ENNReal.ofReal ((p x).toReal * exp (X x)) := by
          rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hp']
      _ = ENNReal.ofReal (((p x).toReal * (q x).toReal) ^ (1 / 2 : ℝ)) := by rw [hX, key]
      _ = (p x * q x) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (mul_pos ha hb).le (by norm_num),
            ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hp', ENNReal.ofReal_toReal hq']
  have h_exp_lint : ∫⁻ x, ENNReal.ofReal (exp (X x)) ∂P ≤
      ∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂(P + Q) := by
    rw [← lintegral_rnDeriv_mul hPρ hX_meas.exp.ennreal_ofReal.aemeasurable]
    exact lintegral_mono_ae h_ae
  have h_exp_int : Integrable (fun x ↦ exp (X x)) P := by
    refine ⟨hX_meas.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (exp_pos _).le)]
    exact (h_exp_lint.trans hcs1).trans_lt ENNReal.one_lt_top
  have h_exp_real : ENNReal.ofReal (∫ x, exp (X x) ∂P) ≤
      ∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂(P + Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_exp_int (ae_of_all _ fun x ↦ (exp_pos _).le)]
    exact h_exp_lint
  -- Integrating `e^y ≥ 1 + y` at `y = X - c` gives `∫ e^X dP ≥ e^c`, with `c = ∫ X dP`.
  set c := ∫ x, X x ∂P with hc_def
  have h_lower : exp c ≤ ∫ x, exp (X x) ∂P := by
    have hg : Integrable (fun x ↦ X x + (1 - c)) P := hX_int.add (integrable_const _)
    have hh : Integrable (fun x ↦ exp (-c) • exp (X x)) P := h_exp_int.const_mul _
    have hle : ∫ x, X x + (1 - c) ∂P ≤ ∫ x, exp (-c) • exp (X x) ∂P :=
      integral_mono hg hh fun x ↦ by
        have h := Real.add_one_le_exp (X x - c)
        simp only [smul_eq_mul, ← Real.exp_add]
        rw [show -c + X x = X x - c by ring]
        linarith
    rw [integral_add hX_int (integrable_const _), integral_const, integral_smul] at hle
    simp only [probReal_univ, smul_eq_mul, one_mul, ← hc_def] at hle
    rw [Real.exp_neg] at hle
    have h1 : 1 ≤ (exp c)⁻¹ * ∫ x, exp (X x) ∂P := by linarith
    rw [le_inv_mul_iff₀ (exp_pos c), mul_one] at h1
    exact h1
  have hc : c = -(1 / 2) * (klDiv P Q).toReal := by
    rw [hc_def, hD_eq, ← integral_const_mul]
  -- Conclusion.
  rw [(EReal.coe_ennreal_toReal hD).symm, ← EReal.coe_neg, EReal.exp_coe,
    ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  calc ENNReal.ofReal (exp (-(klDiv P Q).toReal))
      = ENNReal.ofReal (exp c) ^ 2 := by
        rw [← ENNReal.ofReal_pow (exp_pos _).le, sq, ← Real.exp_add, hc]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (∫ x, exp (X x) ∂P) ^ 2 := by gcongr
    _ ≤ (∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂(P + Q)) ^ 2 := by gcongr
    _ ≤ 2 * ∫⁻ x, min (p x) (q x) ∂(P + Q) := hcs
    _ ≤ 2 * (P A + Q Aᶜ) := by gcongr

end InformationTheory
