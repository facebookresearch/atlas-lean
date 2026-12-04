/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.GrowingPopulationSFS

/-!
# Limit theorems for neutral mutations in an exponentially growing population

Durrett's limit theorems for a supercritical linear birth–death process started from one cell,
whose cells divide at rate `b` and die at rate `d` with `0 ≤ d < b`, and acquire neutral
mutations at rate `ν > 0` (the process of
`Domains.Biology.CancerGenomics.GrowingPopulationSFS`, on the cell tree of
`Domains.Biology.CancerGenomics.BirthDeathTumourTree`). Everything is conditioned on persistence
(`Persists 1 b d`: some cell is alive at every time), and `λ₀ = b - d`.

* `tendsto_immortalFraction` (Eq. (2)): for every `ε > 0`, the fraction of the cells alive at
  time `t` that have an infinite line of descent is within `ε` of `λ₀ / b` with conditional
  probability tending to `1` as `t → ∞`.
* `tendsto_lintegral_aboveCount` (Theorem 1): for `0 < x < 1`, the expected number of mutations
  carried at time `t` by more than a fraction `x` of the cells tends to `ν / (λ₀ x)`.
* `tendsto_lintegral_sampleCount` (Theorem 2, `2 ≤ m < n`): for `n` cells drawn without
  replacement at time `t`, the expected number of mutations carried by exactly `m` of them tends
  to `n ν / (λ₀ m (m - 1))`.
* `tendsto_lintegral_sampleCount_one_div` (Theorem 2, `m = 1`): for `n ≥ 2`, the expected number
  of mutations carried by exactly one of `n` such cells, divided by `n ν t`, tends to `1`.

With time measured so that `b = 1`, `λ₀ = γ` is the Yule rate `γ = λ₀ / b` of the source. The
level-model identities behind these limits (the decomposition by Yule levels, the level fractions
`Beta(1, k)`, the geometric number of mutations per level, Lemma 2.1 and the sums of Theorems 2
and 3) are proved in `Domains.Biology.CancerGenomics.GrowingPopulationSFS`.

## References

* R. Durrett, *Population genetics of neutral mutations in exponentially growing cancer cell
  populations*, Ann. Appl. Probab. 23(1) (2013), 230–250, <https://doi.org/10.1214/11-AAP824>;
  arXiv:1302.2742, Section 1.1 (Eqs. (1), (2), (5), Theorems 1 and 2) and Section 2 (their
  proofs). Locators refer to the arXiv version.
* N. O'Connell, *Yule process approximation for the skeleton of a branching process*, J. Appl.
  Probab. 30 (1993), 725–729.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.GrowingPopulationSFS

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

/-- **Sample site frequency spectrum (Theorem 2, `2 ≤ m < n`).** For the process started from
one cell with division rate `b` and death rate `d`, `0 ≤ d < b`, and neutral mutations at rate
`ν > 0`, under `mutationNoiseLaw` conditioned on persistence of the cell tree, and for natural
`m, n` with `2 ≤ m < n`: the expectation of `sampleCount 1 b d ν t n m` (for each mutation, the
hypergeometric weight of exactly `m` carriers among `n` of the `Z(t)` cells alive at time `t`
drawn without replacement) tends to `n ν / ((b - d) m (m - 1))` as `t → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 2
(Eq. (5), `2 ≤ m < n`), and its proof in Section 2 (sampling `n` individuals from the population
spectrum of Theorem 1). -/
public theorem_wanted tendsto_lintegral_sampleCount {b d ν : ℝ} {n m : ℕ} (hd : 0 ≤ d)
    (hdb : d < b) (hν : 0 < ν) (hm : 2 ≤ m) (hmn : m < n) :
    Tendsto (fun t ↦ ∫⁻ ω, sampleCount 1 b d ν t n m ω
        ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 b d]))
      atTop (𝓝 (ENNReal.ofReal (n * ν / ((b - d) * (m * (m - 1))))))

/-- **Singletons of a sample grow linearly in time (Theorem 2, `m = 1`).** For the process
started from one cell with division rate `b` and death rate `d`, `0 ≤ d < b`, and neutral
mutations at rate `ν > 0`, under `mutationNoiseLaw` conditioned on persistence of the cell tree,
and for natural `n ≥ 2`: the expectation of `sampleCount 1 b d ν t n 1` (for each mutation, the
hypergeometric weight of exactly one carrier among `n` of the cells alive at time `t` drawn
without replacement), divided by `n ν t`, tends to `1` as `t → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 2
(Eq. (5), `m = 1`) and the remark after it (the `n` lineages carry about `n ν` mutations per unit
of the time `γ⁻¹ log (N γ)` the population needs to reach size `N`). -/
public theorem_wanted tendsto_lintegral_sampleCount_one_div {b d ν : ℝ} {n : ℕ} (hd : 0 ≤ d)
    (hdb : d < b) (hν : 0 < ν) (hn : 2 ≤ n) :
    Tendsto (fun t ↦ (∫⁻ ω, sampleCount 1 b d ν t n 1 ω
        ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 b d])).toReal / (n * ν * t))
      atTop (𝓝 1)

end WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted
