/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.DistributionOfFitnessEffects
import MathlibExt.Probability.Distributions.GammaMomentMatching

/-!
# Gamma-plus-lethal DFE and the among-species ratio of the effective size

Galtier and Rousselle (2020) compare the power of genetic drift among animal species through the
distribution of fitness effects (DFE) of new nonsynonymous mutations. A new mutation with
unscaled selection coefficient `s` has population-scaled coefficient `S = c s`, where `c` is
proportional to the effective size `Nₑ` (`c = 4Nₑ` for `S = 4Nₑ s`). In the gamma-plus-lethal
model a fraction `p` of the nonsynonymous mutations is lethal and never segregates, and the
strengths `-S` of the others follow a gamma law with mean `S̄` and shape `β`. Spectra are those
of the Poisson random field (`dfeSFS`, `expectedSFS`).

## Main results

* `gammaDFEOfMean β S̄ = gammaDFE β (β / S̄)`: the gamma DFE with mean scaled coefficient `-S̄`
  (`integral_id_gammaDFEOfMean`) and variance `S̄ ^ 2 / β` (`variance_id_gammaDFEOfMean`) for
  `β, S̄ > 0`; for positive parameters the law determines its shape and mean
  (`gammaDFEOfMean_inj`, from `eq_of_gammaDFE_eq`).
* `gammaLethalDFE p β S̄ = (1 - p)⁺ • gammaDFEOfMean β S̄`: the measure of scaled coefficients of
  the non-lethal mutations. For `β, S̄ > 0` its mass is `(1 - p)⁺` (`gammaLethalDFE_univ`); `p = 0`
  is the pure gamma model (`gammaLethalDFE_zero`), and for `p < 1` and positive `β`, `S̄` the
  measure determines `p`, `β` and `S̄` (`gammaLethalDFE_inj`).
* `dfeSFS_gammaLethalDFE`: for `p ≤ 1` the expected nonsynonymous spectrum is `1 - p` times the
  spectrum under the gamma DFE.
* `tendsto_kimuraFixation_atBot`, `tendsto_expectedSFS_atBot`: as `σ → -∞` the fixation
  probability from a frequency `y < 1` and every segregating class `1 ≤ i < n` of the expected
  spectrum tend to `0`; `tendsto_dfeSFS_add_dirac_atBot`: for `β, S̄ > 0`, replacing the lethal
  class by a point mass `p⁺` at `σ`, each segregating class of the spectrum tends to that of
  `gammaLethalDFE p β S̄` as `σ → -∞`.
* `scaledDFE c ν`: the law of `S = c s` when `s` has law `ν`. Its mean is `c` times the mean of
  `ν` (`integral_id_scaledDFE`), so two species with a shared law of `s` of nonzero mean and
  `S = κ N₁ s`, `S = κ N₂ s` (`κ ≠ 0`, `N₂ ≠ 0`) have mean ratio `N₁ / N₂`
  (`integral_id_scaledDFE_div`). For `c, β, S̄ > 0`, scaling keeps `p` and `β` and multiplies `S̄`
  by `c` (`scaledDFE_gammaLethalDFE`).
* `eq_and_div_eq_of_scaledDFE_eq`: for `κ, N₁, N₂ > 0`, if both scaled measures of a shared `ν`
  are gamma-plus-lethal with lethal fractions below `1` and positive shapes and means, then the
  lethal fractions and shapes agree and `S̄₁ / S̄₂ = N₁ / N₂`;
  `eq_and_div_eq_of_scaledDFE_eq_gammaDFEOfMean` is the pure gamma case, and
  `not_exists_scaledDFE_eq_of_ne` says that different shapes rule out a shared law of `s`.
* `diversityRatio μ θ`: the ratio `π_N / π_S` of expected diversities, each the class `i = 1`
  of the expected spectrum of a sample of two copies. The neutral diversity is `π_S = θ`
  (`expectedSFS_zero_two_one`), so with `θ = 4Nₑμ`, `μ ≠ 0` and `N₂ ≠ 0` it has ratio `N₁ / N₂`
  between species (`expectedSFS_zero_two_one_div`); `π_N / π_S` takes the same value for every
  `θ ≠ 0` (`diversityRatio_eq`), and for `p ≤ 1` the lethal class multiplies it by `1 - p`
  (`diversityRatio_gammaLethalDFE`).

Not formalized: the maximum-likelihood fit of the spectra and the empirical estimates.

## References

* N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
  559–572, doi:10.1534/genetics.120.303622.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open MathlibExt.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.DistributionOfFitnessEffects
open scoped Topology NNReal ENNReal Interval

namespace Domains.Biology.PopulationGenetics.GammaLethalDFE

/-! ### The gamma DFE with a given mean strength -/

/-- **Gamma DFE with mean strength and shape.** For `β, S̄ > 0`, the law of the scaled selection
coefficient `S = -T`, where the strength `T` is gamma distributed with shape `β` and mean `S̄`,
that is, with rate `β / S̄`: `gammaDFE β (β / S̄)`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”. -/
noncomputable def gammaDFEOfMean (β Sbar : ℝ) : Measure ℝ :=
  gammaDFE β (β / Sbar)

/-- **The gamma DFE with mean strength is a probability law.** For `β > 0` and `S̄ > 0`,
`gammaDFEOfMean β S̄` is a probability measure.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”. -/
theorem isProbabilityMeasure_gammaDFEOfMean {β Sbar : ℝ} (hβ : 0 < β) (hS : 0 < Sbar) :
    IsProbabilityMeasure (gammaDFEOfMean β Sbar) :=
  isProbabilityMeasure_gammaDFE hβ (div_pos hβ hS)

/-- **Mean of the gamma DFE with mean strength.** For `β > 0` and `S̄ > 0` the mean scaled
coefficient under `gammaDFEOfMean β S̄` is `-S̄`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction (`S̄ = 4Nₑ s̄`; here `S̄` is the mean
strength, the mean of `-S`). -/
theorem integral_id_gammaDFEOfMean {β Sbar : ℝ} (hβ : 0 < β) (hS : 0 < Sbar) :
    ∫ S, S ∂gammaDFEOfMean β Sbar = -Sbar := by
  rw [gammaDFEOfMean, integral_id_gammaDFE hβ (div_pos hβ hS)]
  field_simp

/-- **Variance of the gamma DFE with mean strength.** For `β > 0` and `S̄ > 0` the variance of
the scaled coefficient under `gammaDFEOfMean β S̄` is `S̄ ^ 2 / β`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”. -/
theorem variance_id_gammaDFEOfMean {β Sbar : ℝ} (hβ : 0 < β) (hS : 0 < Sbar) :
    variance id (gammaDFEOfMean β Sbar) = Sbar ^ 2 / β := by
  rw [gammaDFEOfMean, variance_id_gammaDFE hβ (div_pos hβ hS)]
  field_simp

/-- **The gamma DFE determines its shape and rate.** For positive shapes and rates,
`gammaDFE a r = gammaDFE a' r'` implies `a = a'` and `r = r'`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma DFE” (shape estimates compared among
species). -/
theorem eq_of_gammaDFE_eq {a r a' r' : ℝ} (ha : 0 < a) (hr : 0 < r) (ha' : 0 < a')
    (hr' : 0 < r') (h : gammaDFE a r = gammaDFE a' r') : a = a' ∧ r = r' := by
  have hg : gammaMeasure a r = gammaMeasure a' r' := by
    have h2 := congrArg (fun μ : Measure ℝ => μ.map Neg.neg) h
    have hid : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := funext fun x => neg_neg x
    simpa only [gammaDFE, Measure.map_map measurable_neg measurable_neg, hid,
      Measure.map_id] using h2
  have hm : 0 < a' / r' := div_pos ha' hr'
  have hv : 0 < a' / r' ^ 2 := div_pos ha' (pow_pos hr' 2)
  obtain ⟨h1, h2⟩ := (gammaMeasure_mean_variance_eq_iff ha hr hm hv).mp
    ⟨by rw [hg, integral_id_gammaMeasure ha' hr'],
      by rw [hg, variance_id_gammaMeasure ha' hr']⟩
  constructor
  · rw [h1]
    field_simp
  · rw [h2]
    field_simp

/-- **The gamma DFE with mean strength determines its shape and mean.** For positive
parameters, `gammaDFEOfMean β S̄ = gammaDFEOfMean β' S̄'` if and only if `β = β'` and
`S̄ = S̄'`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma DFE”. -/
theorem gammaDFEOfMean_inj {β Sbar β' Sbar' : ℝ} (hβ : 0 < β) (hS : 0 < Sbar) (hβ' : 0 < β')
    (hS' : 0 < Sbar') :
    gammaDFEOfMean β Sbar = gammaDFEOfMean β' Sbar' ↔ β = β' ∧ Sbar = Sbar' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := eq_of_gammaDFE_eq hβ (div_pos hβ hS) hβ' (div_pos hβ' hS') h
    subst h1
    refine ⟨rfl, ?_⟩
    calc
      Sbar = β / (β / Sbar) := by field_simp
      _ = β / (β / Sbar') := by rw [h2]
      _ = Sbar' := by field_simp
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### The gamma-plus-lethal DFE and its spectrum -/

/-- **Gamma-plus-lethal DFE.** A fraction `p` of new nonsynonymous mutations is lethal and
carries no scaled coefficient on `ℝ`; the others follow the gamma DFE with mean strength `S̄`
and shape `β`. This is the measure `(1 - p)⁺ • gammaDFEOfMean β S̄` of the scaled coefficients
of the non-lethal mutations; the lethal mass `p` is left out. For `p > 1` the factor is `0`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”, and Results,
“Gamma + lethal DFE”. -/
noncomputable def gammaLethalDFE (p β Sbar : ℝ) : Measure ℝ :=
  (1 - p).toNNReal • gammaDFEOfMean β Sbar

/-- **Pure gamma model.** With no lethal class, `gammaLethalDFE 0 β S̄ = gammaDFEOfMean β S̄`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma + lethal DFE” (the case `p_lth = 0` is the
Gamma model). -/
theorem gammaLethalDFE_zero (β Sbar : ℝ) : gammaLethalDFE 0 β Sbar = gammaDFEOfMean β Sbar := by
  simp [gammaLethalDFE]

/-- **Mass of the non-lethal mutations.** For `β > 0` and `S̄ > 0`, the gamma-plus-lethal DFE has
total mass `ENNReal.ofReal (1 - p)`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”. -/
theorem gammaLethalDFE_univ (p : ℝ) {β Sbar : ℝ} (hβ : 0 < β) (hS : 0 < Sbar) :
    gammaLethalDFE p β Sbar univ = ENNReal.ofReal (1 - p) := by
  have := isProbabilityMeasure_gammaDFEOfMean hβ hS
  simp [gammaLethalDFE, ENNReal.ofReal]

/-- **The gamma-plus-lethal DFE is finite.** For `β > 0` and `S̄ > 0`, `gammaLethalDFE p β S̄`
is a finite measure.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”. -/
theorem isFiniteMeasure_gammaLethalDFE (p : ℝ) {β Sbar : ℝ} (hβ : 0 < β) (hS : 0 < Sbar) :
    IsFiniteMeasure (gammaLethalDFE p β Sbar) := by
  have := isProbabilityMeasure_gammaDFEOfMean hβ hS
  unfold gammaLethalDFE
  infer_instance

/-- **The gamma-plus-lethal parameters are determined by the DFE.** For `p, p' < 1` and positive
shapes and means, `gammaLethalDFE p β S̄ = gammaLethalDFE p' β' S̄'` if and only if `p = p'`,
`β = β'` and `S̄ = S̄'`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma + lethal DFE”. -/
theorem gammaLethalDFE_inj {p β Sbar p' β' Sbar' : ℝ} (hp : p < 1) (hp' : p' < 1)
    (hβ : 0 < β) (hS : 0 < Sbar) (hβ' : 0 < β') (hS' : 0 < Sbar') :
    gammaLethalDFE p β Sbar = gammaLethalDFE p' β' Sbar' ↔
      p = p' ∧ β = β' ∧ Sbar = Sbar' := by
  constructor
  · intro h
    have hu := congrArg (fun μ : Measure ℝ => μ univ) h
    simp only [gammaLethalDFE_univ _ hβ hS, gammaLethalDFE_univ _ hβ' hS'] at hu
    have hpp : p = p' := by
      have := (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).mp hu
      linarith
    subst hpp
    have hc : ((1 - p).toNNReal : ℝ≥0∞) ≠ 0 := by
      simpa using hp
    have hμ : gammaDFEOfMean β Sbar = gammaDFEOfMean β' Sbar' := by
      ext s hs
      have hs' := congrArg (fun μ : Measure ℝ => μ s) h
      simp only [gammaLethalDFE, smul_apply, ENNReal.smul_def, smul_eq_mul] at hs'
      exact (ENNReal.mul_right_inj hc ENNReal.coe_ne_top).mp hs'
    exact ⟨rfl, (gammaDFEOfMean_inj hβ hS hβ' hS').mp hμ⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **Spectrum under the gamma-plus-lethal DFE.** For `p ≤ 1`, the expected spectrum under
`gammaLethalDFE p β S̄` is `1 - p` times the spectrum under the gamma DFE:
`dfeSFS (gammaLethalDFE p β S̄) θ n i = (1 - p) dfeSFS (gammaDFEOfMean β S̄) θ n i`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”. -/
theorem dfeSFS_gammaLethalDFE {p : ℝ} (β Sbar θ : ℝ) (n i : ℕ) (hp : p ≤ 1) :
    dfeSFS (gammaLethalDFE p β Sbar) θ n i =
      (1 - p) * dfeSFS (gammaDFEOfMean β Sbar) θ n i := by
  simp only [dfeSFS, gammaLethalDFE, integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hp)]

/-! ### Lethal mutations as the limit of ever stronger selection -/

/-- **Fixation under ever stronger purifying selection.** For an initial frequency `y < 1`,
`kimuraFixation σ y → 0` as `σ → -∞`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma + lethal DFE” (very highly deleterious
alleles are essentially never observed at polymorphic stage). -/
theorem tendsto_kimuraFixation_atBot {y : ℝ} (hy : y < 1) :
    Tendsto (fun σ => kimuraFixation σ y) atBot (𝓝 0) := by
  have h1 : Tendsto (fun σ : ℝ => exp (2 * σ)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have h2 : Tendsto (fun σ : ℝ => exp (2 * (1 - y) * σ)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))
  have hlim : Tendsto (fun σ : ℝ => (exp (2 * σ) - exp (2 * (1 - y) * σ)) /
      (exp (2 * σ) - 1)) atBot (𝓝 ((0 - 0) / (0 - 1))) :=
    (h1.sub h2).div (h1.sub_const 1) (by norm_num)
  rw [show ((0 : ℝ) - 0) / (0 - 1) = 0 by norm_num] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with σ hσ
  have e1 : exp (2 * (1 - y) * σ) = exp (2 * σ) * exp (-2 * σ * y) := by
    rw [← exp_add]
    ring_nf
  have e2 : exp (2 * σ) * exp (-2 * σ) = 1 := by
    rw [← exp_add, show 2 * σ + -2 * σ = 0 by ring, exp_zero]
  have d1 : exp (2 * σ) - 1 ≠ 0 := by
    have : exp (2 * σ) < exp 0 := exp_lt_exp.mpr (by linarith)
    rw [exp_zero] at this
    linarith
  have d2 : 1 - exp (-2 * σ) ≠ 0 := by
    have : exp 0 < exp (-2 * σ) := exp_lt_exp.mpr (by linarith)
    rw [exp_zero] at this
    linarith
  simp only [kimuraFixation, hσ.ne, ↓reduceIte]
  rw [e1, div_eq_div_iff d1 d2]
  linear_combination (exp (-2 * σ * y) - 1) * e2

private theorem sampling_bound (θ σ : ℝ) {n i : ℕ} (hi : 0 < i) (hin : i < n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i) * prfDensity θ σ x‖ ≤
      |θ| * n.choose i := by
  have hc : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  have hbound : 0 ≤ |θ| * (n.choose i : ℝ) := mul_nonneg (abs_nonneg _) hc
  by_cases hx0 : x = 0
  · simp [hx0, prfDensity, hbound]
  by_cases hx1 : x = 1
  · simp [hx1, prfDensity, hbound]
  have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
  have hsub : 0 < 1 - x := sub_pos.mpr hxlt
  have hpowi : x ^ i = x ^ (i - 1) * x := by
    rw [← pow_succ]; congr 1; omega
  have hpown : (1 - x) ^ (n - i) = (1 - x) ^ (n - i - 1) * (1 - x) := by
    rw [← pow_succ]; congr 1; omega
  have heq : (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i) * prfDensity θ σ x =
      (n.choose i : ℝ) * θ * x ^ (i - 1) * (1 - x) ^ (n - i - 1) *
        kimuraFixation σ (1 - x) := by
    rw [prfDensity, hpowi, hpown]
    field_simp
  have hk0 := kimuraFixation_nonneg σ (le_of_lt hsub)
  have hk1 := kimuraFixation_le_one σ (show 1 - x ≤ 1 by linarith [hx.1])
  rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hc, abs_of_nonneg (pow_nonneg hx.1 _),
    abs_of_nonneg (pow_nonneg (le_of_lt hsub) _), abs_of_nonneg hk0]
  calc
    (n.choose i : ℝ) * |θ| * x ^ (i - 1) * (1 - x) ^ (n - i - 1) *
        kimuraFixation σ (1 - x) ≤ (n.choose i : ℝ) * |θ| * 1 * 1 * 1 := by
      gcongr
      · exact pow_le_one₀ hx.1 hx.2
      · exact pow_le_one₀ (le_of_lt hsub) (by linarith [hx.1])
    _ = |θ| * n.choose i := by ring

/-- **Strongly deleterious mutations leave no polymorphism.** For `1 ≤ i < n`, the expected
number `E ξ_i(σ)` of sites with `i` derived copies in a sample of `n` tends to `0` as
`σ → -∞`, for every `θ`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma + lethal DFE”, and Discussion, “3.
Modeling lethal mutations”. -/
theorem tendsto_expectedSFS_atBot (θ : ℝ) {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    Tendsto (fun σ => expectedSFS θ σ n i) atBot (𝓝 0) := by
  have hI : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (l := (atBot : Filter ℝ))
    (F := fun σ x => (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i) * prfDensity θ σ x)
    (f := fun _ => (0 : ℝ)) (fun _ => |θ| * n.choose i)
    (Eventually.of_forall fun σ => by
      have hk : Measurable (kimuraFixation σ) := (continuous_kimuraFixation σ).measurable
      unfold prfDensity
      exact Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun σ => Eventually.of_forall fun x hx => by
      rw [hI] at hx
      exact sampling_bound θ σ hi hin (Ioc_subset_Icc_self hx))
    intervalIntegrable_const
    (Eventually.of_forall fun x hx => by
      rw [hI] at hx
      have hk := tendsto_kimuraFixation_atBot (y := 1 - x) (by linarith [hx.1])
      have := ((hk.const_mul θ).div_const (x * (1 - x))).const_mul
        ((n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i))
      simpa [prfDensity] using this)
  simpa [expectedSFS] using h

/-- **Lethal class as a limit.** Replace the lethal class of the gamma-plus-lethal DFE by a
point mass `p⁺` at the scaled coefficient `σ`. For `β, S̄ > 0` and `1 ≤ i < n`, the expected
spectrum of `gammaLethalDFE p β S̄ + p⁺ • δ_σ` tends to that of `gammaLethalDFE p β S̄` as
`σ → -∞`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma + lethal DFE” (lethal mutations have
probability zero of being observed at polymorphic stage). -/
theorem tendsto_dfeSFS_add_dirac_atBot (p : ℝ) {β Sbar : ℝ} (θ : ℝ) {n i : ℕ} (hβ : 0 < β)
    (hS : 0 < Sbar) (hi : 0 < i) (hin : i < n) :
    Tendsto (fun σ => dfeSFS (gammaLethalDFE p β Sbar + p.toNNReal • Measure.dirac σ) θ n i)
      atBot (𝓝 (dfeSFS (gammaLethalDFE p β Sbar) θ n i)) := by
  have := isFiniteMeasure_gammaLethalDFE p hβ hS
  have h := ((tendsto_expectedSFS_atBot θ hi hin).const_mul (p.toNNReal : ℝ)).const_add
    (dfeSFS (gammaLethalDFE p β Sbar) θ n i)
  rw [mul_zero, add_zero] at h
  refine h.congr fun σ => ?_
  rw [dfeSFS_add_measure _ _ θ hi hin]
  simp [dfeSFS, integral_smul_nnreal_measure, NNReal.smul_def]

/-! ### Scaling and the among-species ratio of drift power -/

/-- **Scaled DFE.** If the unscaled selection coefficient `s` of new mutations has law `ν`,
the population-scaled coefficient `S = c s` has law `ν.map (fun s => c * s)`; for
`S = 4Nₑ s`, `c = 4Nₑ`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction (`S = 4Nₑ s`). -/
noncomputable def scaledDFE (c : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ν.map fun s => c * s

private theorem scaledDFE_scaledDFE (c d : ℝ) (ν : Measure ℝ) :
    scaledDFE c (scaledDFE d ν) = scaledDFE (c * d) ν := by
  rw [scaledDFE, scaledDFE, scaledDFE,
    Measure.map_map (measurable_const_mul c) (measurable_const_mul d)]
  congr 1
  funext s
  simp [mul_assoc]

private theorem scaledDFE_one (ν : Measure ℝ) : scaledDFE 1 ν = ν := by
  simp [scaledDFE]

/-- **Mean of the scaled coefficient.** For every law `ν` of the unscaled coefficient,
`∫ S d(scaledDFE c ν) = c ∫ s dν`; with `c = 4Nₑ`, `S̄ = 4Nₑ s̄`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction (`S̄ = 4Nₑ s̄`). -/
theorem integral_id_scaledDFE (c : ℝ) (ν : Measure ℝ) :
    ∫ S, S ∂scaledDFE c ν = c * ∫ s, s ∂ν := by
  rw [scaledDFE, integral_map (by fun_prop) (by fun_prop), integral_const_mul]

/-- **Ratio of drift power.** If two species share the law `ν` of unscaled effects, with
nonzero mean, and their scaled coefficients are `S = κ N₁ s` and `S = κ N₂ s` with `κ ≠ 0` and
`N₂ ≠ 0`, the ratio of their mean scaled coefficients is `N₁ / N₂`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction (the between-species ratio of `Nₑ` from the
ratio of `S̄`). -/
theorem integral_id_scaledDFE_div {κ N₁ N₂ : ℝ} {ν : Measure ℝ} (hκ : κ ≠ 0) (hN₂ : N₂ ≠ 0)
    (hν : ∫ s, s ∂ν ≠ 0) :
    (∫ S, S ∂scaledDFE (κ * N₁) ν) / (∫ S, S ∂scaledDFE (κ * N₂) ν) = N₁ / N₂ := by
  rw [integral_id_scaledDFE, integral_id_scaledDFE]
  field_simp

/-- **Scaling the gamma DFE.** For `c > 0`, `β > 0` and `S̄ > 0`, the scaled law of a gamma DFE
with mean strength `S̄` and shape `β` is the gamma DFE with mean strength `c S̄` and the same
shape.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction (`S̄ = 4Nₑ s̄`). -/
theorem scaledDFE_gammaDFEOfMean {c β Sbar : ℝ} (hc : 0 < c) (hβ : 0 < β) (hS : 0 < Sbar) :
    scaledDFE c (gammaDFEOfMean β Sbar) = gammaDFEOfMean β (c * Sbar) := by
  rw [scaledDFE, gammaDFEOfMean, gammaDFE_map_const_mul hβ (div_pos hβ hS) hc, gammaDFEOfMean,
    div_div, mul_comm Sbar c]

/-- **Scaling the gamma-plus-lethal DFE.** For `c > 0`, `β > 0` and `S̄ > 0`, scaling keeps the
lethal fraction `p` and the shape `β` and multiplies the mean strength by `c`:
`scaledDFE c (gammaLethalDFE p β S̄) = gammaLethalDFE p β (c S̄)`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction, and Discussion, “3. Modeling lethal
mutations” (an `Nₑ`-independent fraction of lethal mutations). -/
theorem scaledDFE_gammaLethalDFE {c p β Sbar : ℝ} (hc : 0 < c) (hβ : 0 < β) (hS : 0 < Sbar) :
    scaledDFE c (gammaLethalDFE p β Sbar) = gammaLethalDFE p β (c * Sbar) := by
  rw [gammaLethalDFE, gammaLethalDFE, ← scaledDFE_gammaDFEOfMean hc hβ hS, scaledDFE,
    scaledDFE, Measure.map_smul]
  exact (measurable_const_mul c).aemeasurable

/-- **Shared DFE: equal lethal fractions and shapes, and the ratio of `Nₑ`.** Let two species
share the measure `ν` of unscaled coefficients of non-lethal mutations, with scaled coefficients
`S = κ N₁ s` and `S = κ N₂ s` (`κ, N₁, N₂ > 0`). If their scaled measures are the
gamma-plus-lethal DFEs `gammaLethalDFE p₁ β₁ S̄₁` and `gammaLethalDFE p₂ β₂ S̄₂` with
`p₁, p₂ < 1` and positive shapes and means, then `p₁ = p₂`, `β₁ = β₂` and
`S̄₁ / S̄₂ = N₁ / N₂`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction and Results, “Gamma + lethal DFE” (shared
versus species-specific shape parameters). -/
theorem eq_and_div_eq_of_scaledDFE_eq {κ N₁ N₂ p₁ p₂ β₁ β₂ S₁ S₂ : ℝ} {ν : Measure ℝ}
    (hκ : 0 < κ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hp₁ : p₁ < 1) (hp₂ : p₂ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (h₁ : scaledDFE (κ * N₁) ν = gammaLethalDFE p₁ β₁ S₁)
    (h₂ : scaledDFE (κ * N₂) ν = gammaLethalDFE p₂ β₂ S₂) :
    p₁ = p₂ ∧ β₁ = β₂ ∧ S₁ / S₂ = N₁ / N₂ := by
  have hc₁ : 0 < κ * N₁ := mul_pos hκ hN₁
  have hc₂ : 0 < κ * N₂ := mul_pos hκ hN₂
  have e₁ : ν = gammaLethalDFE p₁ β₁ ((κ * N₁)⁻¹ * S₁) := by
    rw [← scaledDFE_gammaLethalDFE (inv_pos.mpr hc₁) hβ₁ hS₁, ← h₁, scaledDFE_scaledDFE,
      inv_mul_cancel₀ hc₁.ne', scaledDFE_one]
  have e₂ : ν = gammaLethalDFE p₂ β₂ ((κ * N₂)⁻¹ * S₂) := by
    rw [← scaledDFE_gammaLethalDFE (inv_pos.mpr hc₂) hβ₂ hS₂, ← h₂, scaledDFE_scaledDFE,
      inv_mul_cancel₀ hc₂.ne', scaledDFE_one]
  obtain ⟨hp, hβ, hS⟩ := (gammaLethalDFE_inj hp₁ hp₂ hβ₁ (by positivity) hβ₂
    (by positivity)).mp (e₁.symm.trans e₂)
  refine ⟨hp, hβ, ?_⟩
  rw [div_eq_div_iff hS₂.ne' hN₂.ne']
  field_simp at hS
  linear_combination hS

/-- **Shared DFE, pure gamma model.** If the scaled laws `S = κ N₁ s` and `S = κ N₂ s` of a
shared law `ν` are gamma DFEs with shapes `β₁`, `β₂` and mean strengths `S̄₁`, `S̄₂` (all
parameters positive), then `β₁ = β₂` and `S̄₁ / S̄₂ = N₁ / N₂`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction and Results, “Gamma DFE”. -/
theorem eq_and_div_eq_of_scaledDFE_eq_gammaDFEOfMean {κ N₁ N₂ β₁ β₂ S₁ S₂ : ℝ}
    {ν : Measure ℝ} (hκ : 0 < κ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (h₁ : scaledDFE (κ * N₁) ν = gammaDFEOfMean β₁ S₁)
    (h₂ : scaledDFE (κ * N₂) ν = gammaDFEOfMean β₂ S₂) :
    β₁ = β₂ ∧ S₁ / S₂ = N₁ / N₂ := by
  rw [← gammaLethalDFE_zero] at h₁ h₂
  obtain ⟨-, hβ, hS⟩ := eq_and_div_eq_of_scaledDFE_eq hκ hN₁ hN₂ zero_lt_one zero_lt_one
    hβ₁ hβ₂ hS₁ hS₂ h₁ h₂
  exact ⟨hβ, hS⟩

/-- **Different shapes rule out a shared DFE.** For `κ, N₁, N₂ > 0`, `p₁, p₂ < 1` and positive
shapes and means, if `β₁ ≠ β₂` there is no measure `ν` whose scaled measures with `S = κ N₁ s`
and `S = κ N₂ s` are `gammaLethalDFE p₁ β₁ S̄₁` and `gammaLethalDFE p₂ β₂ S̄₂`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Results, “Gamma DFE” and “Gamma + lethal DFE”. -/
theorem not_exists_scaledDFE_eq_of_ne {κ N₁ N₂ p₁ p₂ β₁ β₂ S₁ S₂ : ℝ} (hκ : 0 < κ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hp₁ : p₁ < 1) (hp₂ : p₂ < 1) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hβ : β₁ ≠ β₂) :
    ¬ ∃ ν : Measure ℝ, scaledDFE (κ * N₁) ν = gammaLethalDFE p₁ β₁ S₁ ∧
      scaledDFE (κ * N₂) ν = gammaLethalDFE p₂ β₂ S₂ := by
  rintro ⟨ν, h₁, h₂⟩
  exact hβ (eq_and_div_eq_of_scaledDFE_eq hκ hN₁ hN₂ hp₁ hp₂ hβ₁ hβ₂ hS₁ hS₂ h₁ h₂).2.1

/-! ### Diversity -/

/-- **Neutral diversity.** The expected neutral diversity, the class `i = 1` of the expected
spectrum of a sample of `2` copies, is `π_S = θ`; with `θ = 4Nₑμ` this is `π_S = 4Nₑμ`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Discussion, “5. How variable among species is Ne?”
(`π = 4Nₑμ` at mutation–drift equilibrium). -/
theorem expectedSFS_zero_two_one (θ : ℝ) : expectedSFS θ 0 2 1 = θ := by
  simpa using expectedSFS_neutral θ (n := 2) (i := 1) one_pos one_lt_two

/-- **Neutral diversity tracks `Nₑ`.** With a shared mutation rate `μ ≠ 0` and `θ = 4Nₑμ`, the
ratio of neutral diversities of two species is `N₁ / N₂` (for `N₂ ≠ 0`).

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Discussion, “5. How variable among species is Ne?”. -/
theorem expectedSFS_zero_two_one_div {N₁ N₂ μ : ℝ} (hμ : μ ≠ 0) (hN₂ : N₂ ≠ 0) :
    expectedSFS (4 * N₁ * μ) 0 2 1 / expectedSFS (4 * N₂ * μ) 0 2 1 = N₁ / N₂ := by
  rw [expectedSFS_zero_two_one, expectedSFS_zero_two_one]
  field_simp

private theorem expectedSFS_eq_mul (θ σ : ℝ) (n i : ℕ) :
    expectedSFS θ σ n i = θ * expectedSFS 1 σ n i := by
  rw [expectedSFS, expectedSFS, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  simp only [prfDensity]
  ring

private theorem dfeSFS_eq_mul (μ : Measure ℝ) (θ : ℝ) (n i : ℕ) :
    dfeSFS μ θ n i = θ * dfeSFS μ 1 n i := by
  simp_rw [dfeSFS, expectedSFS_eq_mul θ, integral_const_mul]

/-- **Nonsynonymous-to-synonymous diversity ratio.** For nonsynonymous scaled coefficients
distributed by `μ` and neutral synonymous sites, both with scaled mutation rate `θ`, the ratio
`π_N / π_S = dfeSFS μ θ 2 1 / expectedSFS θ 0 2 1` of the expected diversities, each the class
`i = 1` of the expected spectrum of a sample of `2` copies. At `θ = 0` Lean's division by zero
gives `0`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction (`π_N / π_S`, the ratio of nonsynonymous to
synonymous heterozygosity). -/
noncomputable def diversityRatio (μ : Measure ℝ) (θ : ℝ) : ℝ :=
  dfeSFS μ θ 2 1 / expectedSFS θ 0 2 1

/-- **`π_N / π_S` does not depend on the mutation rate.** For `θ ≠ 0`,
`diversityRatio μ θ = dfeSFS μ 1 2 1`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Introduction (`π_N / π_S` is mutation rate-independent).
-/
theorem diversityRatio_eq (μ : Measure ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    diversityRatio μ θ = dfeSFS μ 1 2 1 := by
  rw [diversityRatio, expectedSFS_zero_two_one, dfeSFS_eq_mul]
  field_simp

/-- **Lethal mutations lower `π_N / π_S` by the factor `1 - p`.** For `p ≤ 1`,
`diversityRatio (gammaLethalDFE p β S̄) θ = (1 - p) diversityRatio (gammaDFEOfMean β S̄) θ`.

Source: N. Galtier and M. Rousselle, *How Much Does Ne Vary Among Species?*, Genetics 216 (2020)
559–572, doi:10.1534/genetics.120.303622, Materials and Methods, “Inference methods”. -/
theorem diversityRatio_gammaLethalDFE {p : ℝ} (β Sbar θ : ℝ) (hp : p ≤ 1) :
    diversityRatio (gammaLethalDFE p β Sbar) θ =
      (1 - p) * diversityRatio (gammaDFEOfMean β Sbar) θ := by
  rw [diversityRatio, diversityRatio, dfeSFS_gammaLethalDFE β Sbar θ 2 1 hp, mul_div_assoc]

end Domains.Biology.PopulationGenetics.GammaLethalDFE
