/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.GrowingPopulationSFS
public import Domains.Biology.PopulationGenetics.Coalescent.SFSGrowth

/-!
# Limit theorems for neutral mutations in an exponentially growing population

Durrett's limit theorems for neutral mutations, at rate `ν` per cell or lineage per unit time,
in an exponentially growing population.

**The branching process.** A supercritical linear birth–death process started from one cell,
whose cells divide at rate `b` and die at rate `d` with `0 ≤ d < b` (the process of
`Domains.Biology.CancerGenomics.GrowingPopulationSFS`, on the cell tree of
`Domains.Biology.CancerGenomics.BirthDeathTumourTree`), conditioned on persistence
(`Persists 1 b d`: some cell is alive at every time); `λ₀ = b - d`.

* `tendsto_immortalFraction` (Eq. (2)): for every `ε > 0`, the fraction of the cells alive at
  time `t` that have an infinite line of descent is within `ε` of `λ₀ / b` with conditional
  probability tending to `1` as `t → ∞`.
* `tendsto_lintegral_aboveCount` (Theorem 1): for `0 < x < 1`, the expected number of mutations
  carried at time `t` by more than a fraction `x` of the cells tends to `ν / (λ₀ x)`.
* `tendsto_lintegral_sampleCount` (proof of Theorem 2, `2 ≤ m < n`): for `n` cells drawn without
  replacement at time `t`, the expected number of mutations carried by exactly `m` of them tends
  to `n ν / (λ₀ m (m - 1))`, the value that the proof of Theorem 2 obtains by sampling `n`
  individuals from the population spectrum of Theorem 1.

With time measured so that `b = 1`, `λ₀ = γ` is the Yule rate `γ = λ₀ / b` of the source. The
level-model identities behind these limits (the decomposition by Yule levels, the level fractions
`Beta(1, k)`, the geometric number of mutations per level, Lemma 2.1 and the sums of the proofs
of Theorems 2 and 3) are proved in `Domains.Biology.CancerGenomics.GrowingPopulationSFS`.

**The coalescent (Theorem 2).** Theorem 2 samples `n` individuals from a population whose size
`t` units of time before the present is `N(t) = N e^{-γ t}`, `γ > 0`, and lets `N → ∞`. By
Theorem 8 the genealogy of the sample is Kingman's coalescent run at rate `1 / N(s)`. Measuring
time in units of `N`, pairs of lineages coalesce at rate `1 / expGrowthSize (γ N) s` and
mutations arise at rate `N ν` per lineage: this is the model of
`MathlibExt.Biology.PopulationGenetics.Coalescent.SFSGrowth` with `ρ = γ N` and `θ = 2 N ν`. For
Kingman holding times `K.T` and the time-changed holding times `growthTimes K (γ N)`, the expected
number `E η_{n,m}` of sites at which exactly `m` of the `n` sampled individuals carry the mutant
base is therefore `variableSFS (2 N ν) n (fun k ↦ E[growthTimes K (γ N) k]) m`
(`SFSGrowth.integral_sfs_growth`).

* `tendsto_variableSFS_expSize_div_log` (Theorem 2, `m = 1`): for `n ≥ 2` and `ν > 0`,
  `E η_{n,1} / ((n ν / γ) log (N γ)) → 1` as `N → ∞`.
* `tendsto_variableSFS_expSize` (Theorem 2, `2 ≤ m < n`): as `N → ∞`, `E η_{n,m}` converges to
  `(ν / γ) ∑_{k=2}^{n-1} k C(n-m-1, k-2) / C(n-1, k-1) · E[log (V_k / V_{k+1})]`, where
  `V_k = T_k + ⋯ + T_n` (`epochEnd`) is the standard time at which the epoch with `k` lineages
  ends; in particular `E η_{n,m}` stays bounded as the population grows.

## References

* R. Durrett, *Population genetics of neutral mutations in exponentially growing cancer cell
  populations*, Ann. Appl. Probab. 23(1) (2013), 230–250, <https://doi.org/10.1214/11-AAP824>;
  arXiv:1302.2742, Section 1.1 (Eqs. (1), (2), (5), Theorems 1 and 2), Section 2 (their
  proofs) and Section 3 (Theorem 8, Eq. (31)). Locators refer to the arXiv version.
* N. O'Connell, *Yule approximation for the skeleton of a branching process*, J. Appl. Probab.
  30 (1993), 725–729.
* R. C. Griffiths and S. Tavaré, *The age of a mutation in a general coalescent tree*,
  Stoch. Models 14 (1998), 273–295.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.GrowingPopulationSFS
open MathlibExt.Biology.PopulationGenetics.Coalescent (KingmanTimes)
open MathlibExt.Biology.PopulationGenetics.Coalescent.SFSGrowth (epochEnd growthTimes)
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (sfsKernel variableSFS)

/-- **Fraction of cells with an infinite line of descent (Eq. (2)).** For the cell tree started
from one cell with division rate `b` and death rate `d`, `0 ≤ d < b`, under `noiseLaw 0`
conditioned on persistence (`Persists 1 b d`), and for every `ε > 0`: the conditional probability
that `|Y(t) / Z(t) - (b - d) / b| > ε`, where `Y(t)` (`immortalCount`) is the number of cells
alive at time `t` with an infinite line of descent and `Z(t)` (`popSize`) the number of cells
alive at time `t`, tends to `0` as `t → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Eq. (2)
(`Y₀(t) / Z₀(t) → γ = λ₀ / a₀` in probability, here `a₀ = b`, `λ₀ = b - d`); N. O'Connell,
J. Appl. Probab. 30 (1993). -/
public theorem_wanted tendsto_immortalFraction {b d ε : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hε : 0 < ε) :
    Tendsto (fun t ↦ (noiseLaw 0)[|Persists 1 b d]
      {ω | ε < |(immortalCount 1 b d t ω : ℝ) / popSize 1 b d t ω - (b - d) / b|})
      atTop (𝓝 0)

/-- **Population site frequency spectrum (Theorem 1).** For the process started from one cell
with division rate `b` and death rate `d`, `0 ≤ d < b`, and neutral mutations at rate `ν > 0`,
under `mutationNoiseLaw` conditioned on persistence of the cell tree, and for `0 < x < 1`: the
expected number `F_t(x)` of mutations carried at time `t` by more than a fraction `x` of the
cells (`aboveCount 1 b d ν t x`) tends to `ν / ((b - d) x)` as `t → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Eq. (1) and
Theorem 1 (`F(x) = ν / (γ x)`, time measured so that `a₀ = b = 1`, `γ = λ₀ = b - d`), and its
proof in Section 2. -/
public theorem_wanted tendsto_lintegral_aboveCount {b d ν x : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hν : 0 < ν) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun t ↦ ∫⁻ ω, aboveCount 1 b d ν t x ω
        ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 b d]))
      atTop (𝓝 (ENNReal.ofReal (ν / ((b - d) * x))))

/-- **Sample site frequency spectrum of the branching process (proof of Theorem 2,
`2 ≤ m < n`).** For the process started from one cell with division rate `b` and death rate
`d`, `0 ≤ d < b`, and neutral mutations at rate `ν > 0`, under `mutationNoiseLaw` conditioned on
persistence of the cell tree, and for natural `m, n` with `2 ≤ m < n`: the expectation of
`sampleCount 1 b d ν t n m` (for each mutation, the hypergeometric probability that exactly `m`
of `n` cells drawn without replacement from the `Z(t)` cells alive at time `t` carry it) tends to
`n ν / ((b - d) m (m - 1))` as `t → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of
Theorem 2 (sampling `n` individuals from the population spectrum of Theorem 1 gives the value
`n ν / (γ m (m - 1))` of Eq. (5), `2 ≤ m < n`). -/
public theorem_wanted tendsto_lintegral_sampleCount {b d ν : ℝ} {n m : ℕ} (hd : 0 ≤ d)
    (hdb : d < b) (hν : 0 < ν) (hm : 2 ≤ m) (hmn : m < n) :
    Tendsto (fun t ↦ ∫⁻ ω, sampleCount 1 b d ν t n m ω
        ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 b d]))
      atTop (𝓝 (ENNReal.ofReal (n * ν / ((b - d) * (m * (m - 1))))))

/-- **Singletons in a sample of the exponentially growing coalescent (Theorem 2, `m = 1`).** Let
`K` be Kingman holding times, each measurable, of a sample of `n ≥ 2` individuals under a
probability measure `μ`, and let `0 < γ` and `0 < ν`. For the population size `N e^{-γ t}` at
time `t` before the present and neutral mutations at rate `ν` per lineage, the expected number
`E η_{n,1} = variableSFS (2 N ν) n (fun k ↦ E[growthTimes K (γ N) k]) 1` of sites at which
exactly one of the `n` sampled individuals carries the mutant base (time in units of `N`, as in
the module documentation), divided by `(n ν / γ) log (N γ)`, tends to `1` as `N → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 2
(Eq. (5), `m = 1`), and Section 3 (Theorem 8, the time change to Kingman's coalescent);
R. C. Griffiths and S. Tavaré, Stoch. Models 14 (1998) (the expected spectrum). -/
public theorem_wanted tendsto_variableSFS_expSize_div_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (K : KingmanTimes μ n)
    (hT : ∀ k, Measurable (K.T k)) {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hn : 2 ≤ n) :
    Tendsto (fun N : ℝ ↦ variableSFS (2 * N * ν) n (fun k ↦ μ[growthTimes K (γ * N) k]) 1 /
        (n * ν / γ * Real.log (N * γ)))
      atTop (𝓝 1)

/-- **Sample spectrum of the exponentially growing coalescent (Theorem 2, `2 ≤ m < n`).** Let
`K` be Kingman holding times, each measurable, of a sample of `n` individuals under a probability
measure `μ`, let `0 < γ`, and let `2 ≤ m < n`. For the population size `N e^{-γ t}` at time `t`
before the present and neutral mutations at rate `ν` per lineage, the expected number
`E η_{n,m} = variableSFS (2 N ν) n (fun k ↦ E[growthTimes K (γ N) k]) m` of sites at which
exactly `m` of the `n` sampled individuals carry the mutant base (time in units of `N`, as in the
module documentation) converges, as `N → ∞`, to
`(ν / γ) ∑_{k=2}^{n-1} k C(n-m-1, k-2) / C(n-1, k-1) · E[log (V_k / V_{k+1})]`, where
`V_k = T_k + ⋯ + T_n` (`epochEnd n (fun j ↦ K.T j ω) k`) is the standard time at which the epoch
with `k` lineages ends.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 2
(Eq. (5), `2 ≤ m < n`, and remark (i) after it: bounded independently of the final population
size), and Section 3 (Theorem 8, the time change to Kingman's coalescent); R. C. Griffiths and
S. Tavaré, Stoch. Models 14 (1998) (the expected spectrum). -/
public theorem_wanted tendsto_variableSFS_expSize {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} (K : KingmanTimes μ n)
    (hT : ∀ k, Measurable (K.T k)) {γ ν : ℝ} (hγ : 0 < γ) (hm : 2 ≤ m) (hmn : m < n) :
    Tendsto (fun N : ℝ ↦ variableSFS (2 * N * ν) n (fun k ↦ μ[growthTimes K (γ * N) k]) m)
      atTop (𝓝 (ν / γ * ∑ k ∈ Finset.Icc 2 (n - 1), sfsKernel n m k *
        μ[fun ω ↦ Real.log (epochEnd n (fun j ↦ K.T j ω) k /
          epochEnd n (fun j ↦ K.T j ω) (k + 1))]))

end WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted
