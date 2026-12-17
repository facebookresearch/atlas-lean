/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.WicksellKibbleRatio
public import Mathlib.Probability.HasLaw

import all MathlibExt.Probability.Distributions.WicksellKibbleRatio
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Probability.Moments.Covariance
import Batteries.Tactic.OpenPrivate

/-!
# Beta-value density under the Wicksell–Kibble bivariate gamma law

The ratio theorem and the private joint-law calculation in
`MathlibExt.Probability.Distributions.WicksellKibbleRatio` identify the ratio density, marginals,
and mixed moment. Transfer them along the hypothesized joint law and use the gamma means and
variances to identify the Pearson correlation and ratio of means. This application of the general
statements is derived here.

## References

* [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model for the
  analysis of beta values in DNA methylation studies* (Propositions 1–2, Eqs. (6)–(10),
  pp. 3–4)][weinhold2016betavalues].
-/

@[expose] public section

open private joint_marginals_and_cross_moment
  from MathlibExt.Probability.Distributions.WicksellKibbleRatio

namespace WantedExt.Biology.WicksellKibbleBetaValueWanted

open MeasureTheory ProbabilityTheory Set
open ProbabilityTheory.WicksellKibble (jointPDF ratioPDFReal map_ratio_eq_withDensity)
open scoped ENNReal BigOperators

private noncomputable abbrev Joint (a p q r : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (jointPDF a p q r)

private theorem crossing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M U : Ω → ℝ} {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hMU : HasLaw (fun ω => (M ω, U ω)) (Joint a p q r) P)
    (hM : HasLaw M (gammaMeasure a p) P) (hU : HasLaw U (gammaMeasure a q) P)
    (hcross : (∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂Joint a p q r) =
      ENNReal.ofReal ((a ^ 2 + a * r) / (p * q)))
    (hn : ∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω) :
    covariance M U P / Real.sqrt (variance M P * variance U P) = r := by
  have hMl := hM.memLp (memLp_id_gammaMeasure ha hp)
  have hUl := hU.memLp (memLp_id_gammaMeasure ha hq)
  have hprod : Integrable (fun ω => M ω * U ω) P := hMl.integrable_mul hUl
  have hn' : 0 ≤ᵐ[P] (fun ω => M ω * U ω) := hn.mono fun _ h => (mul_pos h.1 h.2).le
  have hMo : (∫ ω, M ω ∂P) = a / p := hM.integral_eq.trans (integral_id_gammaMeasure ha hp)
  have hUo : (∫ ω, U ω ∂P) = a / q := hU.integral_eq.trans (integral_id_gammaMeasure ha hq)
  have hProd : (∫ ω, M ω * U ω ∂P) = (a ^ 2 + a * r) / (p * q) := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn') (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hprod hn']
    exact (hMU.lintegral_comp (f := fun z => ENNReal.ofReal (z.1 * z.2)) (by fun_prop)).trans
      hcross
  have hV₁ := hM.variance_eq.trans (variance_id_gammaMeasure ha hp)
  have hV₂ := hU.variance_eq.trans (variance_id_gammaMeasure ha hq)
  rw [covariance_eq_sub hMl hUl]
  change ((∫ ω, M ω * U ω ∂P) - (∫ ω, M ω ∂P) * (∫ ω, U ω ∂P)) / _ = r
  rw [hProd, hMo, hUo, hV₁, hV₂]
  have he : a / p ^ 2 * (a / q ^ 2) = (a / (p * q)) ^ 2 := by ring
  rw [he, Real.sqrt_sq (div_pos ha (mul_pos hp hq)).le]
  field_simp [ha.ne', hp.ne', hq.ne']
  ring

/-- For methylated and unmethylated intensities with the Wicksell–Kibble bivariate
gamma law `ProbabilityTheory.WicksellKibble.jointPDF` with common shape `α`, rates
`rateM, rateU` and correlation parameter `ρ`, `b = M / (M + U)` lies in `(0, 1)` almost surely
and has Lebesgue density `ratioPDFReal α θ ρ` with `θ = rateM / rateU`. The marginals have gamma
shape `α` and rates `rateM, rateU`, their Pearson correlation is `ρ`, and `θ = E[U] / E[M]`. In
terms of the rates this density is the source's Eq. (9) (`ratioPDFReal_eq_rates`).

`HasLaw` includes almost-everywhere measurability and equality of the pushforward
measure. Positivity of the intensities follows almost surely from the joint support.
The gamma moment prerequisite is `ProbabilityTheory.lintegral_gammaPDF_mul_rpow`.

Boundary context from the source: as `ρ → 0`, the density recovers the ratio law of
independent gammas with common shape; when their rates are also equal, this is
`ProbabilityTheory.betaMeasure α α`. These limiting remarks are not additional
conclusions of this wanted statement, whose correlation parameter is strictly positive.

Source: L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid,
"A statistical model for the analysis of beta values in DNA methylation studies",
BMC Bioinformatics 17 (2016), 480, Propositions 1–2, Equations (6)–(10),
https://doi.org/10.1186/s12859-016-1347-4. -/
public theorem betaValue_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M U : Ω → ℝ)
    (α rateM rateU ρ : ℝ) (hα : 0 < α) (hrateM : 0 < rateM) (hrateU : 0 < rateU)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hMU : HasLaw (fun ω => (M ω, U ω)) (volume.withDensity (jointPDF α rateM rateU ρ)) P) :
    (∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω ∧
      0 < M ω / (M ω + U ω) ∧ M ω / (M ω + U ω) < 1) ∧
    HasLaw M (gammaMeasure α rateM) P ∧
    HasLaw U (gammaMeasure α rateU) P ∧
    covariance M U P / Real.sqrt (variance M P * variance U P) = ρ ∧
    HasLaw (fun ω => M ω / (M ω + U ω))
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b)) P ∧
    rateM / rateU = (∫ ω, U ω ∂P) / (∫ ω, M ω ∂P) := by
  obtain ⟨hpositive, hfst, hsnd, hcross⟩ :=
    joint_marginals_and_cross_moment hα hrateM hrateU ⟨hρ, hρ₁⟩
  have hm : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMeasure α rateM)
      (Joint α rateM rateU ρ) :=
    ⟨measurable_fst.aemeasurable, hfst⟩
  have hu : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gammaMeasure α rateU)
      (Joint α rateM rateU ρ) :=
    ⟨measurable_snd.aemeasurable, hsnd⟩
  have hM : HasLaw M (gammaMeasure α rateM) P := hm.comp hMU
  have hU : HasLaw U (gammaMeasure α rateU) P := hu.comp hMU
  have hS : Measurable (fun z : ℝ × ℝ => 0 < z.1 ∧ 0 < z.2) := by
    apply measurableSet_setOfPred.mp
    exact (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi)
  have hn : ∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω :=
    (hMU.ae_iff hS).mpr hpositive
  have hlaw : HasLaw (fun z : ℝ × ℝ => z.1 / (z.1 + z.2))
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b))
      (Joint α rateM rateU ρ) :=
    ⟨(by fun_prop), map_ratio_eq_withDensity hα hrateM hrateU ⟨hρ, hρ₁⟩⟩
  refine ⟨?_, hM, hU, crossing hα hrateM hrateU hρ hMU hM hU hcross hn, hlaw.comp hMU, ?_⟩
  · filter_upwards [hn] with ω h
    exact ⟨h.1, h.2, div_pos h.1 (add_pos h.1 h.2),
      (div_lt_one (add_pos h.1 h.2)).mpr (lt_add_of_pos_right _ h.2)⟩
  · rw [hM.integral_eq.trans (integral_id_gammaMeasure hα hrateM),
      hU.integral_eq.trans (integral_id_gammaMeasure hα hrateU)]
    field_simp [hα.ne', hrateM.ne', hrateU.ne']

end WantedExt.Biology.WicksellKibbleBetaValueWanted
