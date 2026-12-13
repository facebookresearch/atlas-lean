/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Genotype-dependent trait variance from unmodelled interaction

This module defines the quantitative trait `traitOutcome` under a gene–environment
interaction model and the genotype-specific trait variance `genotypeVariance`, and proves
`condVariance_traitOutcome_eq`: with `E` independent of `G`, `Var(E) = 1` and
`ε ~ N(0, 1)` independent of `(G, E)`, analysing `Y` against `G` alone gives
`σ_g² = Var(Y | G = g) = (β_E + β_GE g)² + 1` for `g = 0, 1, 2`, so the three
genotype-specific variances are not all equal when `β_GE ≠ 0`.

**Model.** Let `G ∈ {0, 1, 2}` be the minor-allele count at a SNP, `E` an exposure
(environmental or genetic background) with `E` independent of `G` and `Var(E) = 1`, and let
the quantitative trait follow `Y = β₀ + β_G G + β_E E + β_GE GE + ε` with `ε ~ N(0, 1)`
independent of `(G, E)`.

**Proposition.** If `E` is not measured and `Y` is analysed against `G` alone, then
`σ_g² = Var(Y | G = g) = (β_E + β_GE g)² + 1` for `g = 0, 1, 2`. Hence the genotype-specific
variances are unequal whenever `β_GE ≠ 0`, even if `β_G = 0`, and the working model
`Y = β₀ + β_G G + ε_G` is heteroscedastic.

Sources: D. Soave, H. Corvol, N. Panjwani, J. Gong, W. Li, P.-Y. Boëlle, P. R. Durie,
A. D. Paterson, J. M. Rommens, L. J. Strug, L. Sun, "A joint location-scale test improves
power to detect associated SNPs, gene sets, and pathways", American Journal of Human Genetics
97(1) (2015) 125–138, Material and Methods (genetic model and notation), Equations 1–2,
following Paré et al. (2010), https://doi.org/10.1016/j.ajhg.2015.05.015, PMCID PMC4572492.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.GenotypeDependentTraitVarianceWanted

open MeasureTheory ProbabilityTheory

/-- **Quantitative trait under a gene–environment interaction model** (Soave et al. 2015,
Material and Methods, Equation 1). The trait `Y = β₀ + β_G G + β_E E + β_GE G E + ε`
of minor-allele count `G`, exposure `E` and noise `ε`.

Source: Soave et al. (2015), Material and Methods (genetic model and notation). -/
def traitOutcome {Ω : Type*} (β₀ βG βE βGE : ℝ) (G E ε : Ω → ℝ) (ω : Ω) : ℝ :=
  β₀ + βG * G ω + βE * E ω + βGE * (G ω * E ω) + ε ω

/-- **Genotype-specific trait variance** (Soave et al. 2015). The variance `σ_g²` of the trait
under the law conditioned on the event `{G = g}`, as the variance under the normalized
restriction of `μ` to that event.

Source: Soave et al. (2015), Material and Methods (genetic model and notation). -/
noncomputable def genotypeVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (β₀ βG βE βGE : ℝ) (G E ε : Ω → ℝ) (g : ℝ) : ℝ :=
  Var[traitOutcome β₀ βG βE βGE G E ε; (μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}]

/-- The genotype event `{G = g}` is a measurable set. -/
private lemma measurableSet_genotype {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hGm : Measurable G) (g : ℝ) :
    MeasurableSet {ω | G ω = g} :=
  hGm (measurableSet_singleton g)

/-- The indicator of the genotype event `{G = g}` factors through the genotype value. -/
private lemma indicator_genotype_eq {Ω : Type*} (G : Ω → ℝ) (g : ℝ) (ω : Ω) :
    {ω | G ω = g}.indicator 1 ω = (Set.indicator {g} 1 : ℝ → ℝ) (G ω) :=
  Set.indicator_comp_right (s := {g}) G (g := 1) (x := ω)

/-- The genotype-value indicator function is measurable. -/
private lemma measurable_indicator_singleton (g : ℝ) :
    Measurable (Set.indicator {g} 1 : ℝ → ℝ) :=
  measurable_const.indicator (measurableSet_singleton g)

/-- Expectation of a product with the genotype-event indicator factors when the other
factor is a function of a random variable independent of `G`. -/
private lemma integral_indicator_mul_genotype {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G X : Ω → ℝ) (φ : ℝ → ℝ) (g : ℝ)
    (hGm : Measurable G) (hX : Measurable X) (hφ : Measurable φ)
    (hind : IndepFun X G μ) :
    ∫ ω, ({ω | G ω = g}.indicator 1 ω * φ (X ω)) ∂μ
      = (μ {ω | G ω = g}).toReal * ∫ ω, φ (X ω) ∂μ := by
  have hF : Measurable (Set.indicator {g} 1 : ℝ → ℝ) :=
    measurable_indicator_singleton g
  have hfac := (hind.symm.comp hF hφ).integral_fun_mul_eq_mul_integral
    ((hF.comp hGm).aestronglyMeasurable) ((hφ.comp hX).aestronglyMeasurable)
  have hfac2 : (∫ ω, ((Set.indicator {g} 1 : ℝ → ℝ) (G ω) * φ (X ω)) ∂μ)
      = (∫ ω, (Set.indicator {g} 1 : ℝ → ℝ) (G ω) ∂μ) * (∫ ω, φ (X ω) ∂μ) := hfac
  have hpoint : ∀ ω : Ω, {ω | G ω = g}.indicator 1 ω * φ (X ω)
      = (Set.indicator {g} 1 : ℝ → ℝ) (G ω) * φ (X ω) := fun ω => by
    rw [indicator_genotype_eq]
  have hmass : (∫ ω, (Set.indicator {g} 1 : ℝ → ℝ) (G ω) ∂μ)
      = (μ {ω | G ω = g}).toReal := by
    have hpoint2 : ∀ ω : Ω, (Set.indicator {g} 1 : ℝ → ℝ) (G ω)
        = {ω | G ω = g}.indicator 1 ω := fun ω => by
      rw [indicator_genotype_eq]
    rw [integral_congr_ae (ae_of_all _ hpoint2),
      integral_indicator_one (measurableSet_genotype G hGm g), Measure.real]
  rw [integral_congr_ae (ae_of_all _ hpoint), hfac2, hmass]

/-- A function of a random variable independent of `G` keeps its expectation under the
law conditioned on `{G = g}`. -/
private lemma integral_cond_genotype {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G X : Ω → ℝ) (φ : ℝ → ℝ) (g : ℝ)
    (hGm : Measurable G) (hX : Measurable X) (hφ : Measurable φ)
    (hg : μ {ω | G ω = g} ≠ 0)
    (hind : IndepFun X G μ) :
    ∫ ω, φ (X ω) ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})
      = ∫ ω, φ (X ω) ∂μ := by
  have hS := measurableSet_genotype G hGm g
  have htop : μ {ω | G ω = g} ≠ ⊤ := measure_ne_top μ _
  have hrest : (∫ ω, φ (X ω) ∂(μ.restrict {ω | G ω = g}))
      = ∫ ω, ({ω | G ω = g}.indicator 1 ω * φ (X ω)) ∂μ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hω : ω ∈ {ω | G ω = g}
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      simp
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      simp
  have hscale : ((μ {ω | G ω = g})⁻¹).toReal * (μ {ω | G ω = g}).toReal = 1 := by
    rw [← ENNReal.toReal_mul, ENNReal.inv_mul_cancel hg htop, ENNReal.toReal_one]
  rw [integral_smul_measure, hrest,
    integral_indicator_mul_genotype μ G X φ g hGm hX hφ hind]
  change ((μ {ω | G ω = g})⁻¹).toReal * ((μ {ω | G ω = g}).toReal * _) = _
  rw [← mul_assoc, hscale, one_mul]

/-- Under the law conditioned on `{G = g}`, the expectation of a product `φ(E) * ψ(ε)`
factors, since `ε` is independent of `(G, E)` and `E` is independent of `G`. -/
private lemma integral_cond_genotype_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G E ε : Ω → ℝ) (φ ψ : ℝ → ℝ) (g : ℝ)
    (hGm : Measurable G) (hEm : Measurable E) (hεm : Measurable ε)
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hg : μ {ω | G ω = g} ≠ 0)
    (hEG : IndepFun E G μ) (hεindep : IndepFun ε (fun ω => (G ω, E ω)) μ) :
    ∫ ω, (φ (E ω) * ψ (ε ω)) ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})
      = (∫ ω, φ (E ω) ∂μ) * (∫ ω, ψ (ε ω) ∂μ) := by
  have hS := measurableSet_genotype G hGm g
  have htop : μ {ω | G ω = g} ≠ ⊤ := measure_ne_top μ _
  have hF : Measurable (Set.indicator {g} 1 : ℝ → ℝ) :=
    measurable_indicator_singleton g
  have hH : Measurable
      (fun p : ℝ × ℝ => (Set.indicator {g} 1 : ℝ → ℝ) p.1 * φ p.2) :=
    (hF.comp measurable_fst).mul (hφ.comp measurable_snd)
  have hfac := (hεindep.symm.comp hH hψ).integral_fun_mul_eq_mul_integral
    ((hH.comp (hGm.prodMk hEm)).aestronglyMeasurable)
    ((hψ.comp hεm).aestronglyMeasurable)
  have hfac2 : (∫ ω, (((Set.indicator {g} 1 : ℝ → ℝ) (G ω) * φ (E ω))) * ψ (ε ω) ∂μ)
      = (∫ ω, ((Set.indicator {g} 1 : ℝ → ℝ) (G ω) * φ (E ω)) ∂μ)
        * (∫ ω, ψ (ε ω) ∂μ) := hfac
  have hmid : (∫ ω, ((Set.indicator {g} 1 : ℝ → ℝ) (G ω) * φ (E ω)) ∂μ)
      = (μ {ω | G ω = g}).toReal * (∫ ω, φ (E ω) ∂μ) := by
    have hpoint : ∀ ω : Ω, (Set.indicator {g} 1 : ℝ → ℝ) (G ω) * φ (E ω)
        = {ω | G ω = g}.indicator 1 ω * φ (E ω) := fun ω => by
      rw [indicator_genotype_eq]
    rw [integral_congr_ae (ae_of_all _ hpoint)]
    exact integral_indicator_mul_genotype μ G E φ g hGm hEm hφ hEG
  have hrest : (∫ ω, (φ (E ω) * ψ (ε ω)) ∂(μ.restrict {ω | G ω = g}))
      = ∫ ω, (((Set.indicator {g} 1 : ℝ → ℝ) (G ω) * φ (E ω)) * ψ (ε ω)) ∂μ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hω : ω ∈ {ω | G ω = g}
    · rw [Set.indicator_of_mem hω]
      have h1 : (Set.indicator {g} 1 : ℝ → ℝ) (G ω) = 1 := by
        rw [← indicator_genotype_eq, Set.indicator_of_mem hω]
        rfl
      rw [h1, one_mul]
    · rw [Set.indicator_of_notMem hω]
      have h0 : (Set.indicator {g} 1 : ℝ → ℝ) (G ω) = 0 := by
        rw [← indicator_genotype_eq, Set.indicator_of_notMem hω]
      rw [h0, zero_mul, zero_mul]
  have hscale : ((μ {ω | G ω = g})⁻¹).toReal * (μ {ω | G ω = g}).toReal = 1 := by
    rw [← ENNReal.toReal_mul, ENNReal.inv_mul_cancel hg htop, ENNReal.toReal_one]
  have hassoc : ((μ {ω | G ω = g})⁻¹).toReal
        * (((μ {ω | G ω = g}).toReal * (∫ ω, φ (E ω) ∂μ)) * (∫ ω, ψ (ε ω) ∂μ))
      = (((μ {ω | G ω = g})⁻¹).toReal * (μ {ω | G ω = g}).toReal)
        * ((∫ ω, φ (E ω) ∂μ) * (∫ ω, ψ (ε ω) ∂μ)) := by
    ring
  rw [integral_smul_measure]
  change ((μ {ω | G ω = g})⁻¹).toReal * _ = _
  rw [hrest, hfac2, hmid, hassoc, hscale, one_mul]

/-- The noise `ε` is independent of `G`, since it is independent of `(G, E)`. -/
private lemma indepFun_noise_genotype {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G E ε : Ω → ℝ)
    (hεindep : IndepFun ε (fun ω => (G ω, E ω)) μ) :
    IndepFun ε G μ :=
  hεindep.comp measurable_id measurable_fst

/-- The noise `ε ~ N(0, 1)` has variance `1`. -/
private lemma variance_noise_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Ω → ℝ) (hεm : Measurable ε) (hε : μ.map ε = gaussianReal 0 1) :
    Var[ε; μ] = 1 := by
  have h : Var[ε; μ] = Var[id; μ.map ε] := (variance_id_map hεm.aemeasurable).symm
  rw [h, hε, variance_id_gaussianReal]
  simp

/-- Variance of `a + b * X + Y` for uncorrelated `X` and `Y` of unit variance. -/
private lemma variance_affine_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X Y : Ω → ℝ) (a b : ℝ)
    (hX : Measurable X) (mX : MemLp X 2 ν) (mY : MemLp Y 2 ν)
    (vX : Var[X; ν] = 1) (vY : Var[Y; ν] = 1)
    (hcov : cov[X, Y; ν] = 0) :
    Var[fun ω => a + b * X ω + Y ω; ν] = b ^ 2 + 1 := by
  have mX' : MemLp (fun ω => a + b * X ω) 2 ν :=
    (memLp_const a).add (mX.const_mul b)
  have h1 : Var[fun ω => a + b * X ω + Y ω; ν]
      = Var[fun ω => a + b * X ω; ν]
        + 2 * cov[fun ω => a + b * X ω, Y; ν] + Var[Y; ν] :=
    variance_add mX' mY
  have h2 : Var[fun ω => a + b * X ω; ν] = b ^ 2 * Var[X; ν] :=
    (variance_const_add (hX.const_mul b).aestronglyMeasurable a).trans
      (variance_const_mul b X ν)
  have h3 : cov[fun ω => a + b * X ω, Y; ν] = b * cov[X, Y; ν] :=
    (covariance_const_add_left ((mX.const_mul b).integrable one_le_two) a).trans
      (covariance_const_mul_left b)
  rw [h1, h2, h3, hcov, vX, vY]
  ring

/-- On the genotype event `{G = g}`, the trait equals `a + b * E + ε` with
`a = β₀ + βG * g` and `b = βE + βGE * g`, hence almost surely under the conditioned law. -/
private lemma traitOutcome_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G E ε : Ω → ℝ) (β₀ βG βE βGE : ℝ) (g : ℝ)
    (hGm : Measurable G) :
    traitOutcome β₀ βG βE βGE G E ε
      =ᵐ[(μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}]
      (fun ω => (β₀ + βG * g) + (βE + βGE * g) * E ω + ε ω) := by
  have hS := measurableSet_genotype G hGm g
  have hcompl : ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})
      {ω | G ω = g}ᶜ = 0 := by
    have hrr : μ.restrict {ω | G ω = g} {ω | G ω = g}ᶜ = 0 := by
      rw [Measure.restrict_apply hS.compl, Set.compl_inter_self, measure_empty]
    calc ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}) {ω | G ω = g}ᶜ
        = (μ {ω | G ω = g})⁻¹ * μ.restrict {ω | G ω = g} {ω | G ω = g}ᶜ := by
          rw [smul_apply, smul_eq_mul]
      _ = 0 := by rw [hrr, mul_zero]
  apply ae_iff.mpr
  refine measure_mono_null ?_ hcompl
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hω ⊢
  intro hGω
  apply hω
  simp only [traitOutcome]
  rw [hGω]
  ring

/-- **Genotype-dependent trait variance from unmodelled interaction** (Soave et al. 2015).
With `E` independent of `G`, `Var(E) = 1` and `ε ~ N(0, 1)` independent of `(G, E)`, analysing
`Y` against `G` alone gives `σ_g² = Var(Y | G = g) = (β_E + β_GE g)² + 1` for `g = 0, 1, 2`.
Hence, when `β_GE ≠ 0`, the three genotype-specific variances are not all equal — so the
working model `Y = β₀ + β_G G + ε_G` is heteroscedastic — with no condition on `β_G`.
The measurability, square-integrability and positive-genotype-mass hypotheses are the
standard regularity conditions the informal statement leaves implicit. Soave et al. print the
formula without these assumptions on `E`; it fails without `Var(E | G = g) = 1`.

Source: Soave et al. (2015), Material and Methods (genetic model and notation),
Equations 1–2, following Paré et al. (2010). -/
public theorem condVariance_traitOutcome_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G E ε : Ω → ℝ) (β₀ βG βE βGE : ℝ)
    (hG : ∀ ω, G ω = 0 ∨ G ω = 1 ∨ G ω = 2)
    (hGm : Measurable G) (hEm : Measurable E) (hεm : Measurable ε)
    (hE2 : MemLp E 2 μ) (hε2 : MemLp ε 2 μ)
    (hpos : ∀ g : ℝ, (g = 0 ∨ g = 1 ∨ g = 2) → μ {ω | G ω = g} ≠ 0)
    (hEG : IndepFun E G μ)
    (hVarE : Var[E; μ] = 1)
    (hε : μ.map ε = gaussianReal 0 1)
    (hεindep : IndepFun ε (fun ω => (G ω, E ω)) μ) :
    (∀ g : ℝ, (g = 0 ∨ g = 1 ∨ g = 2) →
      genotypeVariance μ β₀ βG βE βGE G E ε g = (βE + βGE * g) ^ 2 + 1) ∧
    (βGE ≠ 0 →
      genotypeVariance μ β₀ βG βE βGE G E ε 0 ≠
        genotypeVariance μ β₀ βG βE βGE G E ε 1 ∨
      genotypeVariance μ β₀ βG βE βGE G E ε 1 ≠
        genotypeVariance μ β₀ βG βE βGE G E ε 2)
    := by
  -- Keep the genotype range; the variance computation needs only the positive mass.
  have _ := hG
  have h1 : ∀ g : ℝ, (g = 0 ∨ g = 1 ∨ g = 2) →
      genotypeVariance μ β₀ βG βE βGE G E ε g = (βE + βGE * g) ^ 2 + 1 := by
    intro g hg
    have hc0 : μ {ω | G ω = g} ≠ 0 := hpos g hg
    have htop : μ {ω | G ω = g} ≠ ⊤ := measure_ne_top μ _
    have hEc : IndepFun ε G μ := indepFun_noise_genotype μ G E ε hεindep
    have hν1 : ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}) Set.univ = 1 := by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hc0 htop]
    have : IsProbabilityMeasure
        ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}) := ⟨hν1⟩
    have tE : (∫ ω, E ω ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        = ∫ ω, E ω ∂μ :=
      integral_cond_genotype μ G E id g hGm hEm measurable_id hc0 hEG
    have tE2 : (∫ ω, E ω ^ 2 ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        = ∫ ω, E ω ^ 2 ∂μ :=
      integral_cond_genotype μ G E (fun x => x ^ 2) g hGm hEm
        (measurable_id.pow_const 2) hc0 hEG
    have tε : (∫ ω, ε ω ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        = ∫ ω, ε ω ∂μ :=
      integral_cond_genotype μ G ε id g hGm hεm measurable_id hc0 hEc
    have tε2 : (∫ ω, ε ω ^ 2 ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        = ∫ ω, ε ω ^ 2 ∂μ :=
      integral_cond_genotype μ G ε (fun x => x ^ 2) g hGm hεm
        (measurable_id.pow_const 2) hc0 hEc
    have tEε : (∫ ω, (E ω * ε ω)
        ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        = (∫ ω, E ω ∂μ) * (∫ ω, ε ω ∂μ) :=
      integral_cond_genotype_mul μ G E ε id id g hGm hEm hεm
        measurable_id measurable_id hc0 hEG hεindep
    have hνtop : (μ {ω | G ω = g})⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
    have hE2μ : Integrable (fun ω => E ω ^ 2) μ := hE2.integrable_sq
    have hε2μ : Integrable (fun ω => ε ω ^ 2) μ := hε2.integrable_sq
    have iE2 : Integrable (fun ω => E ω ^ 2)
        ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}) :=
      (hE2μ.mono_measure μ.restrict_le_self).smul_measure hνtop
    have iε2 : Integrable (fun ω => ε ω ^ 2)
        ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}) :=
      (hε2μ.mono_measure μ.restrict_le_self).smul_measure hνtop
    have vE : ((∫ ω, E ω ^ 2 ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        - (∫ ω, E ω ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})) ^ 2) = 1 := by
      rw [tE, tE2]
      have h := variance_eq_sub hE2
      rw [hVarE] at h
      exact h.symm
    have vε : ((∫ ω, ε ω ^ 2 ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        - (∫ ω, ε ω ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})) ^ 2) = 1 := by
      rw [tε, tε2]
      have h := variance_eq_sub hε2
      rw [variance_noise_eq_one μ ε hεm hε] at h
      exact h.symm
    have hcross : (∫ ω, (E ω * ε ω)
        ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
        = (∫ ω, E ω ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}))
          * (∫ ω, ε ω ∂((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})) := by
      rw [tEε, tE, tε]
    have mEν : MemLp E 2 ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}) :=
      (memLp_two_iff_integrable_sq hEm.aestronglyMeasurable).mpr iE2
    have mεν : MemLp ε 2 ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}) :=
      (memLp_two_iff_integrable_sq hεm.aestronglyMeasurable).mpr iε2
    have wE : Var[E; ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})] = 1 :=
      (variance_eq_sub mEν).trans vE
    have wε : Var[ε; ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})] = 1 :=
      (variance_eq_sub mεν).trans vε
    have hcov0 : cov[E, ε; ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})] = 0 := by
      rw [covariance_eq_sub mEν mεν, sub_eq_zero]
      exact hcross
    have hae := traitOutcome_ae_eq μ G E ε β₀ βG βE βGE g hGm
    have hvar : genotypeVariance μ β₀ βG βE βGE G E ε g
        = Var[fun ω => (β₀ + βG * g) + (βE + βGE * g) * E ω + ε ω;
          (μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g}] := by
      unfold genotypeVariance
      exact variance_congr hae
    rw [hvar]
    exact variance_affine_uncorrelated
      ((μ {ω | G ω = g})⁻¹ • μ.restrict {ω | G ω = g})
      E ε (β₀ + βG * g) (βE + βGE * g) hEm mEν mεν wE wε hcov0
  refine ⟨h1, ?_⟩
  intro hβ
  have e0 := h1 0 (Or.inl rfl)
  have e1 := h1 1 (Or.inr (Or.inl rfl))
  have e2 := h1 2 (Or.inr (Or.inr rfl))
  simp only [mul_zero, add_zero, mul_one] at e0 e1 e2
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c01, c12⟩ := hcon
  have c01' : genotypeVariance μ β₀ βG βE βGE G E ε 0
      = genotypeVariance μ β₀ βG βE βGE G E ε 1 := not_not.mp c01
  have c12' : genotypeVariance μ β₀ βG βE βGE G E ε 1
      = genotypeVariance μ β₀ βG βE βGE G E ε 2 := not_not.mp c12
  rw [e0, e1] at c01'
  rw [e1, e2] at c12'
  have key : βGE ^ 2 = 0 := by linear_combination (c01' - c12') / 2
  have hB0 : βGE = 0 := sq_eq_zero_iff.mp key
  exact hβ hB0

end WantedExt.Biology.StatisticalGenetics.GenotypeDependentTraitVarianceWanted
