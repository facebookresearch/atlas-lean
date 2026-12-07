/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Site-wise Luria–Delbrück limits of mutant cell counts

Theorems 4.1 and 4.3 of Cheek and Antal, for the model of
`Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck`. Starting with one cell, cells divide
independently at rate `1`. At each division, independently over the sites `i` of a finite set
`S` and over the two daughters, a daughter's nucleotide at site `i` equals its parent's with
probability `1 - μ` and equals each of the three other nucleotides with probability `μ / 3`.
The mutant cell count `B_i^{n,μ} = mutantCount u n ω i` is the number of cells alive at the first
time `σₙ` the population has `n` cells whose nucleotide at site `i` differs from the initial
genome `u`. The mutation probabilities form a sequence `μ n ∈ [0, 1]` with `n μ n → θ ≥ 0`.

* `tendsto_integral_mutantCount` (Theorem 4.1): `(B_i^{n, μ n})_{i ∈ S}` converges in
  distribution to independent counts with the Luria–Delbrück distribution with parameter `2θ`.
* `tendsto_siteFrequencySpectrum` (Theorem 4.3): if moreover the number `s n` of sites tends to
  infinity, the empirical distribution of the counts over the sites converges in probability, in
  the weak topology on probability measures on `ℕ`, to the Luria–Delbrück distribution with
  parameter `2θ`.

Convergence in distribution is stated through bounded continuous functions of the counts, and
convergence in probability to the deterministic limit through the neighbourhoods of the limit.
The case `μ = 0`, `θ = 0` of Theorem 4.1 is proved as
`Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck.integral_mutantCount_zero`.

## References

* D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
  arXiv:1905.12355v3 (2020), <https://arxiv.org/abs/1905.12355>: Theorems 4.1 and 4.3, for the
  model of Section 2 and the notation of Sections 3.1–3.3.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SitewiseLuriaDelbruckWanted

open MeasureTheory Filter Topology
open scoped unitInterval NNReal BoundedContinuousFunction
open Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck

/-- **Site-wise Luria–Delbrück limit of mutant cell counts.** Let `S` be a finite set of sites,
`u : S → Nucleotide` the initial genome, `θ ≥ 0`, and `μ n ∈ [0, 1]` mutation probabilities with
`n μ n → θ` as `n → ∞`. Then, as `n → ∞`, the mutant cell counts `(B_i^{n, μ n})_{i ∈ S}` at the
first time the population has `n` cells converge in distribution to independent counts, each
with the Luria–Delbrück distribution with parameter `2θ`: for every bounded continuous function
`f` on `S → ℕ`, `E[f(B^{n, μ n})] → ∫ f d(⊗_{i ∈ S} luriaDelbruck (2θ))`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Theorem 4.1. -/
public theorem_wanted tendsto_integral_mutantCount {S : Type*} [Fintype S] (u : S → Nucleotide)
    (θ : ℝ≥0) (μ : ℕ → I) (hμ : Tendsto (fun n : ℕ => (n : ℝ) * μ n) atTop (𝓝 (θ : ℝ)))
    (f : (S → ℕ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, f (mutantCount u n ω) ∂yuleLaw S (μ n)) atTop
      (𝓝 (∫ b, f b ∂Measure.pi fun _ : S => (luriaDelbruck (2 * θ) : Measure ℕ)))

/-- **Law of large numbers for the site frequency spectrum.** Let `s n` be numbers of sites with
`s n → ∞`, `u n : Fin (s n) → Nucleotide` initial genomes, `θ ≥ 0`, and `μ n ∈ [0, 1]` mutation
probabilities with `n μ n → θ` as `n → ∞`. Then the empirical distribution
`(1 / s n) ∑_{i < s n} δ_{B_i^{n, μ n}}` of the mutant cell counts over the `s n` sites, at the
first time the population has `n` cells, converges in probability, in the weak topology on
probability measures on `ℕ`, to the Luria–Delbrück distribution with parameter `2θ`: for every
neighbourhood `U` of `luriaDelbruck (2θ)`, the probability that the empirical distribution lies
in `U` tends to `1`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Theorem 4.3. -/
public theorem_wanted tendsto_siteFrequencySpectrum (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (u : (n : ℕ) → Fin (s n) → Nucleotide) (θ : ℝ≥0) (μ : ℕ → I)
    (hμ : Tendsto (fun n : ℕ => (n : ℝ) * μ n) atTop (𝓝 (θ : ℝ)))
    {U : Set (ProbabilityMeasure ℕ)} (hU : U ∈ 𝓝 (luriaDelbruck (2 * θ))) :
    Tendsto (fun n : ℕ =>
        yuleLaw (Fin (s n)) (μ n) {ω | siteFrequencySpectrum (mutantCount (u n) n ω) ∈ U})
      atTop (𝓝 1)

end WantedExt.Biology.CancerGenomics.SitewiseLuriaDelbruckWanted
