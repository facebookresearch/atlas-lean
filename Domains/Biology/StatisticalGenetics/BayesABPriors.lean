/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

/-!
# BayesA and BayesB marker-effect priors

The scaled inverse chi-square law, the BayesA/BayesB variance prior with its spike at zero, the
segment and marker-effect priors of a genomic regression, the residual and response laws, and the
single-segment updates of the samplers: the variance conditional, the effect conditional, the
alternating Gibbs step, and the collapsed independence Metropolis–Hastings step. The response law
of one segment at a fixed variance is an instance of the mixed-model response law.

## References

* T. H. E. Meuwissen, B. J. Hayes and M. E. Goddard, "Prediction of total genetic value using
  genome-wide dense marker maps", Genetics 157 (2001), 1819–1829,
  https://doi.org/10.1093/genetics/157.4.1819.
-/

@[expose] public section

namespace MathlibExt.Biology.StatisticalGenetics.BayesABPriors

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open scoped BigOperators ENNReal NNReal

/-- **The scaled inverse chi-square law.** Scaled inverse chi-square with real degrees of freedom
and variance scale; `gammaMeasure` uses shape and rate. The probability interpretation requires
`ν, s2 > 0`. -/
noncomputable def scaledInverseChiSquare (ν s2 : ℝ) : Measure ℝ :=
  (gammaMeasure (ν / 2) (1 / 2)).map (fun w => ν * s2 / w)

/-- **The scaled inverse chi-square density.** For `v > 0`,
`(ν s2 / 2) ^ (ν / 2) / Γ(ν / 2) * v ^ (-(ν / 2 + 1)) * exp(-ν s2 / (2 v))`, and `0` for
`v ≤ 0`. -/
noncomputable def inverseChiSquareDensity (ν s2 v : ℝ) : ℝ :=
  if 0 < v then
    (ν * s2 / 2) ^ (ν / 2) / Real.Gamma (ν / 2) *
      v ^ (-(ν / 2 + 1)) * Real.exp (-(ν * s2 / (2 * v)))
  else 0

/-- **The scaled Student density.** Density of `√s2 t_ν`, with real positive degrees of freedom
and variance scale. -/
noncomputable def studentDensity (ν s2 t : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi * s2) * Real.Gamma (ν / 2)) *
    (1 + t ^ 2 / (ν * s2)) ^ (-(ν + 1) / 2)

/-- **The Student t law.** The measure with density `studentDensity ν 1` with respect to
Lebesgue measure. -/
noncomputable def studentMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (studentDensity ν 1 t))

/-- **The centered isotropic Gaussian on a segment.** The multivariate Gaussian on `ℝ^d` with
mean `0` and covariance `v I`. -/
noncomputable def segmentGaussian (d : ℕ) (v : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- **The BayesA/BayesB variance prior.** `π = 0` gives BayesA; `0 ≤ π ≤ 1` gives the BayesB
spike and slab. -/
noncomputable def variancePrior (ν s2 π : ℝ) : Measure ℝ :=
  ENNReal.ofReal π • Measure.dirac 0 +
    ENNReal.ofReal (1 - π) • scaledInverseChiSquare ν s2

/-- **The joint prior of a segment's variance and effects.** Draw the variance `v` from
`variancePrior ν s2 π`, then the effects from `segmentGaussian d v`. -/
noncomputable def segmentPrior (d : ℕ) (ν s2 π : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (variancePrior ν s2 π).bind fun v =>
    (segmentGaussian d v).map (fun g => (v, g))

/-- **The marker-effect prior.** The product over the segments `j` of
`segmentPrior (d j) ν s2 π`. -/
noncomputable def markerPrior (m : ℕ) (d : Fin m → ℕ) (ν s2 π : ℝ) :
    Measure ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) :=
  Measure.pi (fun j => segmentPrior (d j) ν s2 π)

/-- **The residual law.** `n` independent `N(0, σe2)` residuals. -/
noncomputable def residualLaw (n : ℕ) (σe2 : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 σe2)

/-- **The genomic response.** For marker draws and residuals `z`,
`yᵢ = μ + ∑ⱼ ∑ₖ xᵢⱼₖ gⱼₖ + eᵢ`, where `gⱼ` are the effects of segment `j` and `e` the
residuals. -/
noncomputable def genomicResponse (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ)
    (z : ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) × (Fin n → ℝ)) :
    Fin n → ℝ :=
  fun i => μ + ∑ j, ∑ k, x i j k * (z.1 j).2 k + z.2 i

/-- **The response law given the markers.** Independent responses
`yᵢ ~ N(μ + ∑ⱼ ∑ₖ xᵢⱼₖ gⱼₖ, σe2)`, where `gⱼ` are the effects of segment `j`. -/
noncomputable def responseGivenMarkers (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ) (σe2 : ℝ≥0)
    (z : (j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gaussianReal (μ + ∑ j, ∑ k, x i j k * (z j).2 k) σe2)

/-- **The variance conditional.** A specified version of the variance conditional. At the atom,
positive spike weight selects `δ₀`; conditioning on nonzero effects selects the conjugate slab. -/
noncomputable def varianceUpdate (d : ℕ) (ν s2 π : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  if 0 < π ∧ g = 0 then Measure.dirac 0
  else scaledInverseChiSquare (ν + d) ((ν * s2 + ∑ k, g k ^ 2) / (ν + d))

/-- **Normalization of a measure.** `(P univ)⁻¹ • P`, the probability measure proportional to
`P` when its total mass is finite and positive. -/
noncomputable def normalize {α : Type*} [MeasurableSpace α] (P : Measure α) : Measure α :=
  (P Set.univ)⁻¹ • P

/-- **The segment likelihood.** For a segment update, `b` is the intercept plus contributions of
the other, fixed segments; `X` consists of this segment's genotype codes. -/
noncomputable def likelihood (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0)
    (g : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∏ i, gaussianPDF (b i + ∑ k, X i k * g k) σe2 (y i)

/-- **The segment posterior.** The prior `segmentPrior d ν s2 π` reweighted by the segment
likelihood of its effects, then normalized. -/
noncomputable def segmentPosterior (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  normalize ((segmentPrior d ν s2 π).withDensity
    (fun z => likelihood d n X b y σe2 z.2))

/-- **The effect conditional.** The Gaussian `segmentGaussian d v` reweighted by the segment
likelihood, then normalized: the effects given the variance `v` and the data. -/
noncomputable def effectUpdate (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0) (v : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  normalize ((segmentGaussian d v).withDensity (likelihood d n X b y σe2))

/-- **The alternating Gibbs variance step.** Draw the effects from `effectUpdate` at the current
variance `v`, then a new variance from `varianceUpdate`. -/
noncomputable def gibbsVarianceStep (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) (v : ℝ) : Measure ℝ :=
  (effectUpdate d n X b y σe2 v).bind (varianceUpdate d ν s2 π)

/-- **The collapsed segment likelihood.** The likelihood with this segment's effects integrated
out. -/
noncomputable def collapsedWeight (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, likelihood d n X b y σe2 g ∂segmentGaussian d v

/-- **The collapsed variance posterior.** The variance prior reweighted by the collapsed segment
likelihood, then normalized. -/
noncomputable def collapsedPosterior (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) : Measure ℝ :=
  normalize ((variancePrior ν s2 π).withDensity (collapsedWeight d n X b y σe2))

/-- **The collapsed Metropolis–Hastings step.** Independence Metropolis–Hastings using the
variance prior as proposal.
The acceptance ratio therefore contains only the collapsed likelihood weights. -/
noncomputable def collapsedMHStep (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) (v : ℝ) : Measure ℝ :=
  let q := variancePrior ν s2 π
  let a := fun v' => min 1
    (collapsedWeight d n X b y σe2 v' / collapsedWeight d n X b y σe2 v)
  q.withDensity a + (1 - ∫⁻ v', a v' ∂q) • Measure.dirac v

/-- **The fixed-variance response law of one segment.** The fixed-variance response law, an
instance of the mixed-model prerequisite. -/
theorem map_segment_response (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (v : ℝ) (hv : 0 ≤ v) (σe2 : ℝ≥0) :
    ((segmentGaussian d v).prod (segmentGaussian n σe2)).map
      (fun z => toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) b +
        toEuclideanLin X z.1 + z.2) =
      multivariateGaussian (toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) b)
        (phenCov X (v • 1) ((σe2 : ℝ) • 1)) := by
  let : IsProbabilityMeasure (segmentGaussian d v) := by
    unfold segmentGaussian
    infer_instance
  let : IsProbabilityMeasure (segmentGaussian n σe2) := by
    unfold segmentGaussian
    infer_instance
  exact map_mixedModel_response Prod.fst Prod.snd measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id) 1 b X (v • 1) ((σe2 : ℝ) • 1)
    (Matrix.PosSemidef.one.smul hv) (Matrix.PosSemidef.one.smul σe2.coe_nonneg)
    (by simp [Measure.map_fst_prod, segmentGaussian])
    (by simp [Measure.map_snd_prod, segmentGaussian])

end MathlibExt.Biology.StatisticalGenetics.BayesABPriors
