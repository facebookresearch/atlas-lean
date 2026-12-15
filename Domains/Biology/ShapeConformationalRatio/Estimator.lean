/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Sample
public import Mathlib.Probability.Moments.Variance

/-! # Estimator bounds -/

@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

/-- Local unbiasedness and the regularity conditions of `cramerRao_general`. -/
def RegularEstimator (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ) : Prop :=
  Measurable (sampleDensity k ℓ p) ∧
  (∀ᶠ q in 𝓝 p, ∫ x, sampleDensity k ℓ q x ∂sampleReference k ℓ = 1) ∧
  AEStronglyMeasurable (fun x => deriv (fun q => sampleDensity k ℓ q x) p)
    (sampleReference k ℓ) ∧
  Integrable (fun x => deriv (fun q => sampleDensity k ℓ q x) p ^ 2 /
    sampleDensity k ℓ p x) (sampleReference k ℓ) ∧
  AEStronglyMeasurable T (sampleReference k ℓ) ∧
  Integrable (fun x => T x ^ 2 * sampleDensity k ℓ p x) (sampleReference k ℓ) ∧
  (∀ᶠ q in 𝓝 p, ∫ x, T x * sampleDensity k ℓ q x ∂sampleReference k ℓ = q) ∧
  HasDerivAt (fun q => ∫ x, sampleDensity k ℓ q x ∂sampleReference k ℓ)
    (∫ x, deriv (fun q => sampleDensity k ℓ q x) p ∂sampleReference k ℓ) p ∧
  HasDerivAt (fun q => ∫ x, T x * sampleDensity k ℓ q x ∂sampleReference k ℓ)
    (∫ x, T x * deriv (fun q => sampleDensity k ℓ q x) p ∂sampleReference k ℓ) p

theorem sampleDensity_nonneg (k ℓ : ℕ) (p : ℝ) (x : Sample k ℓ) :
    0 ≤ sampleDensity k ℓ p x := by
  exact mul_nonneg (Finset.prod_nonneg fun i _ =>
      Domains.Biology.ShapeConformationalRatio.shapeDensity_nonneg _ _)
    (Finset.prod_nonneg fun j _ => Domains.Biology.ShapeConformationalRatio.shapeDensity_nonneg _ _)

theorem cramerRao_sample (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ)
    (h : RegularEstimator k ℓ p T) :
    1 / fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p ≤
      ∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ := by
  rcases h with ⟨_, hnorm, hs, hI, hT, hT2, hunbiased, hnorm', hT'⟩
  simpa using cramerRao_general (g := fun q : ℝ => q)
    (sampleDensity_nonneg k ℓ) hnorm hs hI hT hT2 hunbiased hnorm' hT'

end WantedExt.Biology.ShapeConformationalRatioWanted

namespace Domains.Biology.ShapeConformationalRatio

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ShapeConformationalRatioWanted
open MathlibExt.Probability.Statistics.FisherInformation

theorem one_div_le_of_le {S C V : ℝ} (hV : 0 ≤ V) (hSC : S ≤ C) (h : 1 ≤ S * V) :
    1 / C ≤ V := by
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    nlinarith [mul_nonneg (sub_nonneg.2 hSC) hV]
  rw [div_le_iff₀ hC]
  nlinarith [mul_nonneg (sub_nonneg.2 hSC) hV]

theorem information_nonneg (p : ℝ) : 0 ≤ information p :=
  integral_nonneg fun x => div_nonneg (sq_nonneg _) (shapeDensity_nonneg p x)

theorem integral_lawOf' {k ℓ : ℕ} {p : ℝ} (hm : Measurable (sampleDensity k ℓ p)) (f : Sample k ℓ →
    ℝ) :
    ∫ x, f x ∂lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p =
      ∫ x, sampleDensity k ℓ p x * f x ∂sampleReference k ℓ := by
  rw [lawOf, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (sampleDensity k ℓ p x)) hm.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  rw [ENNReal.toReal_ofReal (sampleDensity_nonneg k ℓ p x), smul_eq_mul]

theorem variance_eq {k ℓ : ℕ} {p : ℝ} {T : Sample k ℓ → ℝ} (hreg : RegularEstimator k ℓ p T) :
    variance T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p) =
      ∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ := by
  rcases hreg with ⟨hm, _, _, _, hT, _, hunb, _, _⟩
  have hac : lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p ≪ sampleReference k ℓ :=
    withDensity_absolutelyContinuous _ _
  have hTm : AEMeasurable T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p) :=
    hT.aemeasurable.mono_ac hac
  rw [variance_eq_integral hTm, integral_lawOf' hm]
  have hmean : (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p)[T] = p := by
    rw [integral_lawOf' hm]
    have := hunb.self_of_nhds
    simpa [mul_comm] using this
  rw [hmean]
  congr 1; funext x; ring


theorem estimator_bounds {k ℓ : ℕ} {p : ℝ} {T : Sample k ℓ → ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : RegularEstimator k ℓ p T) (hI : information (1 / 2) ≤ 2.155) :
    let V := variance T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p)
    V = (∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ) ∧
    1 / ((k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ≤ V ∧
    1 / ((k + ℓ : ℕ) * max (information p) (information (1 - p))) ≤ V ∧
    (p = 1 / 2 →
      1 / ((k + ℓ : ℕ) * information (1 / 2)) ≤ V ∧
      1 / (2.155 * (k + ℓ : ℕ)) ≤ V ∧
      (information (1 / 2) ≤ 2.15 → 1 / (2.15 * (k + ℓ : ℕ)) ≤ V)) := by
  intro V
  have hV : V = ∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ :=
    variance_eq hreg
  have hV0 : 0 ≤ V := by
    rw [hV]; exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sampleDensity_nonneg k ℓ p x)
  have key : 1 ≤ fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p * V := by
    obtain ⟨_, hnorm, hs, hI', hT, hT2, hunb, hnorm', hT'⟩ := hreg
    have := sq_deriv_le_fisherInformation_mul (g := fun q : ℝ => q) (sampleDensity_nonneg k ℓ)
      hnorm hs hI' hT hT2 hunb hnorm' hT'
    rw [hV]
    simpa using this
  have hS := fisherInformation_sample (k := k) (ℓ := ℓ) hp
  rw [hS] at key
  have hIp := information_nonneg p
  have hIp' := information_nonneg (1 - p)
  refine ⟨hV, one_div_le_of_le hV0 le_rfl key, ?_, ?_⟩
  · refine one_div_le_of_le hV0 ?_ key
    push_cast
    have h1 : (k : ℝ) * information p ≤ k * max (information p) (information (1 - p)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k)
    have h2 : (ℓ : ℝ) * information (1 - p) ≤ ℓ * max (information p) (information (1 - p)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg ℓ)
    linarith
  · intro hp2
    subst hp2
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e] at key
    have key' : 1 ≤ ((k + ℓ : ℕ) : ℝ) * information (1 / 2) * V := by
      push_cast; linarith
    have hn : (0 : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨one_div_le_of_le hV0 le_rfl key', ?_, ?_⟩
    · refine one_div_le_of_le hV0 ?_ key'
      rw [mul_comm (2.155 : ℝ)]
      exact mul_le_mul_of_nonneg_left hI hn
    · intro h215
      refine one_div_le_of_le hV0 ?_ key'
      rw [mul_comm (2.15 : ℝ)]
      exact mul_le_mul_of_nonneg_left h215 hn


theorem deriv_sq_div_eq_deriv_log_sq_mul (F : ℝ → ℝ) (hF0 : ∀ q, 0 ≤ F q) (p : ℝ) :
    deriv F p ^ 2 / F p = deriv (fun q => Real.log (F q)) p ^ 2 * F p := by
  rcases (hF0 p).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  by_cases hd : DifferentiableAt ℝ F p
  · have hlog : HasDerivAt (fun q => Real.log (F q)) (deriv F p / F p) p :=
      hd.hasDerivAt.log hpos.ne'
    rw [hlog.deriv]
    field_simp
  · rw [deriv_zero_of_not_differentiableAt hd]
    by_cases hder : deriv (fun q => Real.log (F q)) p = 0
    · rw [hder]; simp
    · exfalso
      apply hd
      have hd2 : DifferentiableAt ℝ (fun q => Real.log (F q)) p :=
        differentiableAt_of_deriv_ne_zero hder
      have hderiv := hd2.hasDerivAt
      have hne : ∀ᶠ q in 𝓝[≠] p, Real.log (F q) ≠ 0 := by
        by_cases hlp : Real.log (F p) = 0
        · have := hderiv.eventually_ne (c := 0) hder
          exact this
        · have hcont := hd2.continuousAt
          have : ∀ᶠ q in 𝓝 p, Real.log (F q) ≠ 0 :=
            hcont.eventually_ne hlp
          exact eventually_nhdsWithin_of_eventually_nhds this
      have hev : ∀ᶠ q in 𝓝 p, 0 < F q := by
        have hpos' : ∀ᶠ q in 𝓝[≠] p, 0 < F q := by
          filter_upwards [hne] with q hq
          rcases (hF0 q).eq_or_lt with h | h
          · exfalso; apply hq; rw [← h]; simp
          · exact h
        filter_upwards [eventually_nhdsWithin_iff.1 hpos'] with q hq
        by_cases hqp : q = p
        · rw [hqp]; exact hpos
        · exact hq hqp
      have heq : (fun q => Real.exp (Real.log (F q))) =ᶠ[𝓝 p] F := by
        filter_upwards [hev] with q hq
        exact Real.exp_log hq
      exact (hd2.exp).congr_of_eventuallyEq heq.symm



/- Second conjunct of the Fisher-information bound: the information is the expected squared
log-score. -/
theorem information_eq (p : ℝ) :
    information p = ∫ x : ℝ,
      deriv (fun q => Real.log (shapeDensity q x)) p ^ 2 * shapeDensity p x := by
  unfold information fisherInformation
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact deriv_sq_div_eq_deriv_log_sq_mul (fun q => shapeDensity q x)
    (fun q => shapeDensity_nonneg q x) p

end Domains.Biology.ShapeConformationalRatio
