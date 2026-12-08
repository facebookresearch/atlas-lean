/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.BayesABPriors

@[expose] public section

namespace WantedExt.Biology.BayesABPriorsWanted

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.BayesABPriors
open scoped BigOperators ENNReal NNReal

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
