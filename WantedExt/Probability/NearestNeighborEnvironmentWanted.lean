/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.NearestNeighborEnvironment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators ProbabilityTheory

namespace MathlibExt.Probability.NearestNeighborEnvironment

open MathlibExt.Probability.MarkovChainConstruction

/-- **IID nearest-neighbor environments and the annealed path law.** Each site of `ℤ^d`
has a probability row on the `2d` signed coordinate steps. A probability law `ν` on rows
gives the product environment law. From the designated starting site `x₀` (take `x₀ = 0`
for the origin), the quenched Markov law always uses the row at the current site in the
same environment, including on revisits. The annealed probability is the integral of
these conditional probabilities against the product environment law.

Strict ellipticity means almost-sure positivity at every site and step. Uniform
ellipticity places one deterministic positive lower bound outside the almost-sure
quantifier. Directional escape means that the real dot products tend to `+∞`.

Rows use nonnegative extended-real weights; normalization makes every weight at most one.
The row law is required to be a probability measure, and cylinder and averaging formulas
are stated for measurable events. There is no probability row law in dimension zero.

Sources:
* [DirectionalWalk, lines 12–92](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalWalk.lean#L12-L92)
* [DirectionalBallisticity, lines 10–85](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalBallisticity.lean#L10-L85)
* [VelocityHemisphere, lines 10–83](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VelocityHemisphere.lean#L10-L83) -/
theorem_wanted iid_annealedLaw_specification (d : ℕ)
    (ν : Measure (Row d)) [IsProbabilityMeasure ν] (x₀ : Site d) :
    Fintype.card (Step d) = 2 * d ∧
    (∀ p : Row d, (∑ e, p.val e = 1) ∧ ∀ e : Step d, p.val e ≤ 1) ∧
    iidLaw ν = Measure.infinitePi (fun _ : Site d ↦ ν) ∧
    (∀ x : Site d, (iidLaw ν).map (fun ω ↦ ω x) = ν) ∧
    (∀ (s : Finset (Site d)) (t : Site d → Set (Row d)),
      (∀ x ∈ s, MeasurableSet (t x)) →
        iidLaw ν ((↑s : Set (Site d)).pi t) = ∏ x ∈ s, ν (t x)) ∧
    (∀ (ω : Environment d) (x : Site d) (s : Set (Site d)), MeasurableSet s →
      transition ω x s = ∑ e, (ω x).val e * s.indicator 1 (x + displacement e)) ∧
    (∀ ω : Environment d,
      IsProbabilityMeasure (quenchedLaw ω x₀) ∧
      quenchedLaw ω x₀ = markovChainMeasure (transition ω) (Measure.dirac x₀) ∧
      (quenchedLaw ω x₀).map (fun p ↦ p 0) = Measure.dirac x₀ ∧
      (∀ (n : ℕ) (p : Path d),
        quenchedLaw ω x₀ {q | ∀ k ≤ n, q k = p k} =
          ({x₀} : Set (Site d)).indicator 1 (p 0) *
            ∏ k ∈ Finset.range n, transition ω (p k) {p (k + 1)})) ∧
    Measurable (fun ω ↦ quenchedLaw ω x₀) ∧
    IsProbabilityMeasure (annealedLaw ν x₀) ∧
    annealedLaw ν x₀ = quenchedKernel x₀ ∘ₘ iidLaw ν ∧
    (annealedLaw ν x₀).map (fun p ↦ p 0) = Measure.dirac x₀ ∧
    (∀ s : Set (Path d), MeasurableSet s →
      annealedLaw ν x₀ s = ∫⁻ ω, quenchedLaw ω x₀ s ∂iidLaw ν) ∧
    (StrictlyElliptic (iidLaw ν) ↔
      ∀ᵐ ω ∂iidLaw ν, ∀ (x : Site d) (e : Step d), 0 < (ω x).val e) ∧
    (UniformlyElliptic (iidLaw ν) ↔
      ∃ κ : ℝ≥0∞, 0 < κ ∧
        ∀ᵐ ω ∂iidLaw ν, ∀ (x : Site d) (e : Step d), κ ≤ (ω x).val e) ∧
    (∀ (ℓ : Fin d → ℝ) (p : Path d), EscapesInDirection ℓ p ↔
      Tendsto (fun n ↦ ∑ i, (p n i : ℝ) * ℓ i) atTop atTop)

end MathlibExt.Probability.NearestNeighborEnvironment
