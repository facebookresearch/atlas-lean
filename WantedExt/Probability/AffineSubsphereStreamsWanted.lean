/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.SubsphereRegressionModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open MathlibExt.Probability.SubsphereRegression

namespace WantedExt.Probability.AffineSubsphereStreams

/-- Affine subsphere tests and fixed-horizon Gaussian streams, expressed using the existing
model. An `n`-plane has an orthogonal center and positive radius with squared norms summing
to one. Its law pushes normalized spherical volume forward by the affine point map; the
weighted functional is the extended supremum with real exponent `d / 16`. Lower integrals
allow arbitrary extended-nonnegative test functions. The zero-dimensional spherical law is
zero; positive dimension is required only when asserting that a test law is a probability.

On a finite state type with measurable singletons, independent standard Gaussian rows have
exact inner-product labels. Execution starts at the initial PMF, uses one-based transition
times, and mixes ambient probability outputs at the horizon. A suffix starts at its specified
state and preserves the original transition indices and output measures. Borel transition
atoms and unit concentration at every output state are separate predicates: the angular
suffix estimate requires unit concentration, whereas the Euclidean-radius estimate allows
arbitrary ambient probability outputs. These fixed-horizon definitions are distinct from
completed stopping PMFs and their joint and fixed-signal admissibility conditions.

Source: OpenAI, [SubsphereCurrent.lean][source], lines 10–97, 125–184, 237–322 and 386–423.

[source]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean -/
public theorem_wanted affineSubsphereTestsAndFixedHorizonStreams (d n T : ℕ)
    (J : Type*) [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] :
    (∀ A : AffineTest d n,
      Module.finrank ℝ A.space = n ∧
      A.center ∈ A.spaceᗮ ∧
      0 < A.radius ∧
      ‖A.center‖ ^ 2 + A.radius ^ 2 = 1 ∧
      (∀ u : Metric.sphere (0 : A.space) 1,
        (A.point u : EuclideanSpace ℝ (Fin d)) =
          A.center + A.radius • (u.val : EuclideanSpace ℝ (Fin d))) ∧
      A.law = (((volume : Measure A.space).toSphere Set.univ)⁻¹ •
        (volume : Measure A.space).toSphere).map A.point ∧
      (∀ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞,
        A.lowerMean g = ∫⁻ y, g y ∂A.law) ∧
      (0 < n → IsProbabilityMeasure A.law)) ∧
    (∀ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞,
      radiusWeightedFunctional n g =
        ⨆ A : AffineTest d n,
          (ENNReal.ofReal A.radius) ^ ((d : ℝ) / 16) * A.lowerMean g) ∧
    FixedStream.rowsLaw (EuclideanSpace ℝ (Fin d)) T =
      Measure.pi (fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    (∀ L : FixedStream (EuclideanSpace ℝ (Fin d)) J T,
      (∀ q : J, IsProbabilityMeasure (L.output q)) ∧
      (∀ s : EuclideanSpace ℝ (Fin d), ∀ x : Fin T → EuclideanSpace ℝ (Fin d),
        L.run s x 0 = L.initial ∧
        (∀ i : ℕ, ∀ hi : i < T,
          L.run s x (i + 1) = (L.run s x i).bind
            (fun q ↦ L.transition (i + 1) q (x ⟨i, hi⟩, ⟪x ⟨i, hi⟩, s⟫))) ∧
        (∀ i : ℕ, T ≤ i → L.run s x (i + 1) = L.run s x i) ∧
        L.outputLaw s x = (L.run s x T).toMeasure.bind L.output ∧
        IsProbabilityMeasure (L.outputLaw s x) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B →
          L.outputLaw s x B = ∑ q : J, L.run s x T q * L.output q B)) ∧
      (∀ offset k : ℕ, ∀ v : J,
        (L.suffix offset k v).initial = PMF.pure v ∧
        (∀ t : ℕ, ∀ q : J, ∀ obs : EuclideanSpace ℝ (Fin d) × ℝ,
          (L.suffix offset k v).transition t q obs =
            L.transition (offset + t) q obs) ∧
        (∀ q : J, (L.suffix offset k v).output q = L.output q)) ∧
      (L.BorelRules ↔
        ∀ t : ℕ, ∀ q a : J,
          Measurable (fun obs : EuclideanSpace ℝ (Fin d) × ℝ ↦
            L.transition t q obs a)) ∧
      (L.UnitConcentrated ↔ ∀ q : J, ∀ᵐ y ∂L.output q, ‖y‖ = 1))

end WantedExt.Probability.AffineSubsphereStreams
