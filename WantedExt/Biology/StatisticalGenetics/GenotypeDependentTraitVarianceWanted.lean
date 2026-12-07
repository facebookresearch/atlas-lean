/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Genotype-dependent trait variance from unmodelled interaction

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
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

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
public theorem_wanted condVariance_traitOutcome_eq {Ω : Type*} [MeasurableSpace Ω]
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

end WantedExt.Biology.StatisticalGenetics.GenotypeDependentTraitVarianceWanted
