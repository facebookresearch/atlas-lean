/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.BayesABPriorsWanted

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open scoped BigOperators ENNReal NNReal

/-- **The scaled inverse chi-square law.** Scaled inverse chi-square with real degrees of freedom
and variance scale; `gammaMeasure` uses shape and rate. The probability interpretation requires
`ν, s2 > 0`. -/
noncomputable def scaledInverseChiSquare (ν s2 : ℝ) : Measure ℝ :=
  (gammaMeasure (ν / 2) (1 / 2)).map (fun w => ν * s2 / w)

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

noncomputable def studentMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (studentDensity ν 1 t))

noncomputable def segmentGaussian (d : ℕ) (v : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- **The BayesA/BayesB variance prior.** `π = 0` gives BayesA; `0 ≤ π ≤ 1` gives the BayesB
spike and slab. -/
noncomputable def variancePrior (ν s2 π : ℝ) : Measure ℝ :=
  ENNReal.ofReal π • Measure.dirac 0 +
    ENNReal.ofReal (1 - π) • scaledInverseChiSquare ν s2

noncomputable def segmentPrior (d : ℕ) (ν s2 π : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (variancePrior ν s2 π).bind fun v =>
    (segmentGaussian d v).map (fun g => (v, g))

noncomputable def markerPrior (m : ℕ) (d : Fin m → ℕ) (ν s2 π : ℝ) :
    Measure ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) :=
  Measure.pi (fun j => segmentPrior (d j) ν s2 π)

noncomputable def residualLaw (n : ℕ) (σe2 : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 σe2)

noncomputable def genomicResponse (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ)
    (z : ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) × (Fin n → ℝ)) :
    Fin n → ℝ :=
  fun i => μ + ∑ j, ∑ k, x i j k * (z.1 j).2 k + z.2 i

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

noncomputable def normalize {α : Type*} [MeasurableSpace α] (P : Measure α) : Measure α :=
  (P Set.univ)⁻¹ • P

/-- **The segment likelihood.** For a segment update, `b` is the intercept plus contributions of
the other, fixed segments; `X` consists of this segment's genotype codes. -/
noncomputable def likelihood (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0)
    (g : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∏ i, gaussianPDF (b i + ∑ k, X i k * g k) σe2 (y i)

noncomputable def segmentPosterior (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  normalize ((segmentPrior d ν s2 π).withDensity
    (fun z => likelihood d n X b y σe2 z.2))

noncomputable def effectUpdate (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0) (v : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  normalize ((segmentGaussian d v).withDensity (likelihood d n X b y σe2))

noncomputable def gibbsVarianceStep (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) (v : ℝ) : Measure ℝ :=
  (effectUpdate d n X b y σe2 v).bind (varianceUpdate d ν s2 π)

/-- **The collapsed segment likelihood.** The likelihood with this segment's effects integrated
out. -/
noncomputable def collapsedWeight (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, likelihood d n X b y σe2 g ∂segmentGaussian d v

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

/-- **Distributional identities of the BayesA and BayesB priors.** There are finitely many nonempty
segments, real degrees of freedom `ν > 0`, variance scale `s2 > 0`, and `π ∈ [0,1]`.
BayesA is the `π = 0` instance of the independently generated segment hierarchy.
Each coordinate marginal, including a scalar segment, is `√s2 t_ν`,
with the ratio of its density to every centered normal density `N(0, σ2)`,
`σ2 > 0`, tending to infinity as the effect tends to positive infinity;
its variance conditional has degrees of freedom `ν+d` and scale
`(ν s2 + gᵀg)/(ν+d)`. Disintegration identities specify conditional versions.

BayesB has zero variance and zero effects on the same event almost surely, of
probability `π`. For positive residual variance, the same variance conditional
remains valid given data and the effects. Its specified alternating Gibbs step
is trapped at zero when `π > 0`. The displayed collapsed independence
Metropolis–Hastings step preserves the variance posterior and can leave zero
when `π < 1`; drawing effects afterward reconstructs the joint posterior.
Other segments are held fixed during this single-segment data update.
This states distributional identities, not a quantitative shrinkage comparison.

Source: T. H. E. Meuwissen, B. J. Hayes and M. E. Goddard,
"Prediction of total genetic value using genome-wide dense marker maps",
Genetics 157 (2001), 1819–1829, https://doi.org/10.1093/genetics/157.4.1819. -/
theorem_wanted bayesA_bayesB_marker_priors (m : ℕ) (hm : 0 < m) (d : Fin m → ℕ)
    (hd : ∀ j, 0 < d j) (ν s2 π : ℝ) (hν : 0 < ν) (hs2 : 0 < s2)
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) :
    IsProbabilityMeasure (scaledInverseChiSquare ν s2) ∧
    scaledInverseChiSquare ν s2 =
      volume.withDensity (fun v => ENNReal.ofReal (inverseChiSquareDensity ν s2 v)) ∧
    IsProbabilityMeasure (studentMeasure ν) ∧
    (∀ σ2 : ℝ≥0, 0 < σ2 →
      Filter.Tendsto (fun t => studentDensity ν s2 t / gaussianPDFReal 0 σ2 t)
        Filter.atTop Filter.atTop) ∧
    (∀ p : ℝ, p = 0 ∨ p = π →
      IsProbabilityMeasure (markerPrior m d ν s2 p) ∧
      iIndepFun (fun j z => z j) (markerPrior m d ν s2 p) ∧
      (∀ j, (markerPrior m d ν s2 p).map (fun z => z j) = segmentPrior (d j) ν s2 p) ∧
      (∀ j,
        IsProbabilityMeasure (segmentPrior (d j) ν s2 p) ∧
        (segmentPrior (d j) ν s2 p).map Prod.fst = variancePrior ν s2 p ∧
        (segmentPrior (d j) ν s2 p).map Prod.snd =
          (variancePrior ν s2 p).bind (segmentGaussian (d j)) ∧
        Measurable (varianceUpdate (d j) ν s2 p) ∧
        (∀ g, IsProbabilityMeasure (varianceUpdate (d j) ν s2 p g)) ∧
        segmentPrior (d j) ν s2 p =
          ((segmentPrior (d j) ν s2 p).map Prod.snd).bind
            (fun g => (varianceUpdate (d j) ν s2 p g).map (fun v => (v, g)))) ∧
      (∀ n : ℕ, ∀ σe2 : ℝ≥0,
        IndepFun Prod.fst Prod.snd ((markerPrior m d ν s2 p).prod (residualLaw n σe2)) ∧
        iIndepFun (fun i e => e i) (residualLaw n σe2) ∧
        (∀ i, (residualLaw n σe2).map (fun e => e i) = gaussianReal 0 σe2) ∧
        ∀ (μ : ℝ) (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ),
          Measurable (genomicResponse m n d μ x) ∧
          ((markerPrior m d ν s2 p).prod (residualLaw n σe2)).map
            (fun z => (z.1, genomicResponse m n d μ x z)) =
              (markerPrior m d ν s2 p).bind (fun z =>
                (responseGivenMarkers m n d μ x σe2 z).map (fun y => (z, y))))) ∧
    (∀ j (k : Fin (d j)),
      (segmentPrior (d j) ν s2 0).map (fun z => z.2 k) =
        (studentMeasure ν).map (fun t => Real.sqrt s2 * t) ∧
      (segmentPrior (d j) ν s2 0).map (fun z => z.2 k) =
        volume.withDensity (fun t => ENNReal.ofReal (studentDensity ν s2 t))) ∧
    (variancePrior ν s2 π) {0} = ENNReal.ofReal π ∧
    (∀ j,
      (segmentPrior (d j) ν s2 π) {z | z.2 = 0} = ENNReal.ofReal π ∧
      (∀ᵐ z ∂segmentPrior (d j) ν s2 π, z.1 = 0 ↔ z.2 = 0)) ∧
    (∀ j (n : ℕ) (hn : 0 < n) (X : Matrix (Fin n) (Fin (d j)) ℝ)
        (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0), 0 < σe2 →
      let P := segmentPosterior (d j) n ν s2 π X b y σe2
      let C := collapsedPosterior (d j) n ν s2 π X b y σe2
      IsProbabilityMeasure P ∧ IsProbabilityMeasure C ∧
      (∀ v, 0 < collapsedWeight (d j) n X b y σe2 v ∧
        collapsedWeight (d j) n X b y σe2 v < ⊤) ∧
      Measurable (effectUpdate (d j) n X b y σe2) ∧
      (∀ v, IsProbabilityMeasure (effectUpdate (d j) n X b y σe2 v)) ∧
      P.map Prod.fst = C ∧
      P = (P.map Prod.snd).bind
        (fun g => (varianceUpdate (d j) ν s2 π g).map (fun v => (v, g))) ∧
      effectUpdate (d j) n X b y σe2 0 = Measure.dirac 0 ∧
      (0 < π → gibbsVarianceStep (d j) n ν s2 π X b y σe2 0 = Measure.dirac 0) ∧
      Measurable (collapsedMHStep (d j) n ν s2 π X b y σe2) ∧
      (∀ v, IsProbabilityMeasure (collapsedMHStep (d j) n ν s2 π X b y σe2 v)) ∧
      C.bind (collapsedMHStep (d j) n ν s2 π X b y σe2) = C ∧
      (π < 1 → 0 < collapsedMHStep (d j) n ν s2 π X b y σe2 0 {v | v ≠ 0}) ∧
      (C.bind (collapsedMHStep (d j) n ν s2 π X b y σe2)).bind
        (fun v => (effectUpdate (d j) n X b y σe2 v).map (fun g => (v, g))) = P)

end WantedExt.Biology.BayesABPriorsWanted
