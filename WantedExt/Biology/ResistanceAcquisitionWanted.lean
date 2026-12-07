/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

namespace WantedExt.Biology.ResistanceAcquisitionWanted

open MathlibExt.Probability.LinearBirthDeath

/-- **Birth-count estimate `B(T)`.** For per-capita birth rate `b`, death rate `d`, `N₀` cells at
time `0` and time `T`, `birthCount b d T N₀` is `b N₀ m(T) / (b - d)`, where `m(T)` is the mean
size at time `T` of the linear birth–death population started from one individual, written as
the sum `∑' n, n * prob b d T n` (`MathlibExt.Probability.LinearBirthDeath.prob`); that mean
is `e^{(b-d)T}` (`MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob`), so this is the
count `b N₀ e^{(b-d)T} / (b - d)` (`acquisition_approx`). Hata et al. call it "the number of
birth events from day 0 to the end of the experiment". Meaningful for `0 ≤ d < b` and `0 ≤ T`.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269,
Online Methods ("Mathematical modeling of evolution of T790M from drug tolerant cells"). -/
noncomputable def birthCount (b d T : ℝ) (N₀ : ℕ) : ℝ :=
  b * N₀ * (∑' n : ℕ, (n : ℝ) * prob b d T n) / (b - d)

/-- **Acquisition probability `R(T)`.** For per-birth resistance-mutation probability `μ`,
`acquisitionProb b d μ T N₀` is `R(T) = 1 - (1 - μ)^{B(T)}` with `B(T) = birthCount b d T N₀`:
treating the number of births as fixed at `B(T)`, with each birth's daughter mutating
independently with probability `μ`, this is the probability that at least one resistance
mutation has arisen by time `T`. Hata et al. write it `R`, "the fraction of PC9 drug tolerant
pools that acquire a T790M mutation as a function of time (`T`)". Meaningful for `0 ≤ μ ≤ 1`,
`0 ≤ d < b` and `0 ≤ T`.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269,
Online Methods ("Mathematical modeling of evolution of T790M from drug tolerant cells"). -/
noncomputable def acquisitionProb (b d μ T : ℝ) (N₀ : ℕ) : ℝ :=
  1 - (1 - μ) ^ birthCount b d T N₀

/-- **Probability of acquiring resistance in a growing drug-tolerant population.** Let
`0 ≤ d < b` be the death and birth rates of the cells of a drug-tolerant population of `N₀`
cells at time `0`, let `0 < μ < 1` be the probability that the daughter of a birth acquires a
given resistance mutation, and let `T ≥ 0`. Write `B = B(T)` for the birth-count estimate
(`birthCount b d T N₀`) and `R = R(T) = 1 - (1 - μ)^B` for the acquisition probability
(`acquisitionProb b d μ T N₀`). Then:

1. `B = b N₀ e^{(b-d)T} / (b - d)`;
2. `μ B / (1 + μ B) ≤ R ≤ μ B`: the approximation `R ≈ μ B` for `μ B ≪ 1`, so `R / (μ B) → 1`
   as `μ B → 0`.

The upper bound's Bernoulli condition `1 ≤ B` needs no extra hypothesis: since
`e^{(b-d)T} ≥ 1` and `b / (b - d) ≥ 1`, `B ≥ N₀`, so it holds whenever `N₀ ≥ 1`; with `N₀ = 0`,
`B = R = μ B = 0` and both claims hold trivially.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., *Tumor cells can follow distinct
evolutionary paths to become resistant to epidermal growth factor receptor inhibition*,
Nat. Med. 22 (2016), 262–269, Online Methods ("Mathematical modeling of evolution of T790M from
drug tolerant cells": the model, the count `b N₀ e^{(b-d)T} / (b - d)` of births on `[0, T]`,
and the approximation of `1 - (1 - μ)^{b N₀ e^{(b-d)T} / (b - d)}` by
`μ b N₀ e^{(b-d)T} / (b - d)`), <https://doi.org/10.1038/nm.4040>. -/
public theorem_wanted acquisition_approx (b d μ T : ℝ) (N₀ : ℕ) (hd : 0 ≤ d) (hdb : d < b)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 ≤ T) :
    birthCount b d T N₀ = b * N₀ * Real.exp ((b - d) * T) / (b - d) ∧
    μ * birthCount b d T N₀ / (1 + μ * birthCount b d T N₀) ≤
      acquisitionProb b d μ T N₀ ∧
    acquisitionProb b d μ T N₀ ≤ μ * birthCount b d T N₀

end WantedExt.Biology.ResistanceAcquisitionWanted
