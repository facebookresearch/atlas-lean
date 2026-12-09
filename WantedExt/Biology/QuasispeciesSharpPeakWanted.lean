/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.QuasispeciesSharpPeak
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace WantedExt.Biology.QuasispeciesSharpPeakWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Dynamics.QuasispeciesSharpPeak
open scoped BigOperators ENNReal

/-- **Quasispecies distribution of the sharp-peak Galton–Watson process.**
Fix an alphabet size `κ ≥ 2`, and genome lengths `ℓ ≥ 1` and mutation probabilities
`0 < q < 1` along a sequence with `ℓ → ∞`, `q → 0` and `ℓq → a ∈ (0,∞)`. Starting from one
individual, each individual of type `u` has Poisson(`A(u)`) children with `A(w*) = σ > 1`
and `A = 1` elsewhere, mutating independently per locus with probability `q`.
The process survives with positive probability. Conditionally on non-extinction, for each
Hamming class `k` and each term of the sequence, the class frequency converges almost surely,
as the generation `n → ∞`, to a deterministic limit `L`; along the sequence these limits tend
to `0` for every `k` when `σe^{-a} ≤ 1`, and to the quasispecies weights
`(σe^{-a}-1)(a^k/k!)∑_{i≥1}i^k/σ^i` when `σe^{-a} > 1`.

The single-individual initial condition follows the source model section, and
the almost-sure inner limits follow its appeal to the multitype Galton–Watson
limit theory; frequencies and the series are totalized as above.

Source: J. Dalmau, "The distribution of the quasispecies for a Galton–Watson
process on the sharp peak landscape", Journal of Applied Probability 53(2) (2016),
606–613, https://doi.org/10.1017/jpr.2016.25; arXiv:1411.4488v4, §2 pp. 4–5 (model)
and Theorem 1, §3 p. 6, https://doi.org/10.48550/arXiv.1411.4488. -/
public theorem_wanted quasispecies_sharp_peak
    (κ : ℕ) (hκ : 2 ≤ κ)
    (σ a : ℝ) (hσ : 1 < σ) (ha : 0 < a)
    (ℓ : ℕ → ℕ) (q : ℕ → ℝ)
    (hℓ : Tendsto ℓ atTop atTop)
    (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 a))
    (hℓpos : ∀ j, 1 ≤ ℓ j)
    (hqmem : ∀ j, 0 < q j ∧ q j < 1)
    (Ω : ℕ → Type*) [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    (wstar : ∀ j, Genotype κ (ℓ j))
    (X : ∀ j, ℕ → Ω j → (Genotype κ (ℓ j) → ℕ))
    (ξ : ∀ j, ℕ → Genotype κ (ℓ j) → ℕ → Ω j → ℕ)
    (μ : ∀ j, ℕ → Genotype κ (ℓ j) → ℕ → ℕ → Ω j → Genotype κ (ℓ j))
    (hmodel : ∀ j, IsSharpPeakProcess (P j) κ (ℓ j) σ (q j) (wstar j)
      (X j) (ξ j) (μ j)) :
    (∀ j, 0 < (P j).real (survivalSet κ (ℓ j) (X j))) ∧
      (σ * Real.exp (-a) ≤ 1 →
        ∀ k, ∃ L : ℕ → ℝ,
          (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j)
            (survivalSet κ (ℓ j) (X j))),
            Tendsto (fun n => classFreq κ (ℓ j) (wstar j) k (X j n ω))
              atTop (𝓝 (L j))) ∧
          Tendsto L atTop (𝓝 0)) ∧
      (1 < σ * Real.exp (-a) →
        ∀ k, ∃ L : ℕ → ℝ,
          (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j)
            (survivalSet κ (ℓ j) (X j))),
            Tendsto (fun n => classFreq κ (ℓ j) (wstar j) k (X j n ω))
              atTop (𝓝 (L j))) ∧
          Tendsto L atTop (𝓝 (quasispeciesLimit σ a k)))

end WantedExt.Biology.QuasispeciesSharpPeakWanted
