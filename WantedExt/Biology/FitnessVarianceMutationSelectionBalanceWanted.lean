/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MutationSelectionBalance
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.FitnessVarianceMutationSelectionBalanceWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open MathlibExt.Biology.PopulationGenetics.MutationSelectionBalance

/-- **Fitness variance from deleterious mutations at mutation–selection balance.**
For a finite, nonempty class of sites, mutation rates `uᵢ > 0` and semidominant selection
coefficients `0 < sᵢ ≤ 1/2`, ignore drift and take a nonfixated deleterious-allele equilibrium
`qᵢ < 1` of selection followed by mutation, with genotype fitnesses `1, 1 - sᵢ, 1 - 2sᵢ`.
The rare-mutation regime is quantified by `uᵢ ≤ εsᵢ`, where `0 < ε < 1`.

The semidominant recurrence has `qᵢ = uᵢ / (sᵢ(1 + uᵢ))`, hence `qᵢ ≈ uᵢ / sᵢ`.
The prerequisite `diploidStep_mult_fixed` gives exactly `uᵢ / sᵢ` for multiplicative fitnesses;
here `hfix` uses the semidominant homozygote disadvantage `2sᵢ` instead of `2sᵢ - sᵢ²`.
At any allele frequency `x`, Hardy–Weinberg allele dosage has law `Bin(2, x)` and fitness
`1 - sᵢ k`, whose additive variance is `2x(1 - x)sᵢ²`. At the semidominant equilibrium,
`0 ≤ 2uᵢsᵢ - Vᵢ ≤ 3uᵢ²` makes the site's leading variance `2uᵢsᵢ` precise.

The product of the dosage laws specifies independent sites. Variance of the additive fitness
`1 - ∑ᵢ sᵢ kᵢ` is therefore `∑ᵢ Vᵢ`. Its leading term is `∑ᵢ 2uᵢsᵢ = 2U s̄`, with
`U = ∑ᵢ uᵢ` and mutation-weighted `s̄ = (∑ᵢ uᵢsᵢ) / U`. The relative error is at most
`3ε/2`, which tends to zero in the rare-mutation regime. The leading variance per mutation is
`2sᵢ`, so stronger selection contributes more variance per mutation. Finiteness and
nonemptiness ensure that all sums exist and that `U > 0`; binomial laws supply probability
normalisation and finite second moments. This statement concerns the additive fitness
component and does not impose nonnegativity on its sum across sites.

Source: A. Eyre-Walker, *Genetic architecture of a complex trait and its implications for
fitness and genome-wide association studies*, PNAS 107 (2010), 1752–1756,
https://doi.org/10.1073/pnas.0906182107, Results (argument following Fig. 2) and Discussion
(categories of mutations). The error bounds give a precise deterministic interpretation of
the source's approximations. -/
theorem_wanted fitnessVariance_at_mutationSelectionBalance {ι : Type*} [Fintype ι]
    [Nonempty ι] (u s : ι → ℝ) (q : ι → unitInterval) (ε : ℝ)
    (hs : ∀ i, 0 < s i ∧ s i ≤ 1 / 2) (hu : ∀ i, 0 < u i)
    (hε : 0 < ε ∧ ε < 1) (hrare : ∀ i, u i ≤ ε * s i)
    (hq : ∀ i, (q i : ℝ) < 1)
    (hfix : ∀ i, diploidStep (s i) (2 * s i) (u i) (q i) = (q i : ℝ)) :
    let U := ∑ i, u i
    let sMean := (∑ i, u i * s i) / U
    let V := fun i => variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, q i)
    let Vtotal := variance (fun k : ι → ℝ => 1 - ∑ i, s i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, q i)))
    (∀ i, (q i : ℝ) = u i / (s i * (1 + u i))) ∧
    (∀ (i : ι) (x : unitInterval),
      variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, x) =
        2 * (x : ℝ) * (1 - (x : ℝ)) * s i ^ 2) ∧
    (∀ i, 0 ≤ 2 * u i * s i - V i ∧ 2 * u i * s i - V i ≤ 3 * u i ^ 2) ∧
    Vtotal = ∑ i, V i ∧
    (∑ i, 2 * u i * s i) = 2 * U * sMean ∧
    (∀ i, (2 * u i * s i) / u i = 2 * s i) ∧
    0 ≤ 2 * U * sMean - Vtotal ∧
    2 * U * sMean - Vtotal ≤ (3 / 2) * ε * (2 * U * sMean)

end WantedExt.Biology.FitnessVarianceMutationSelectionBalanceWanted
