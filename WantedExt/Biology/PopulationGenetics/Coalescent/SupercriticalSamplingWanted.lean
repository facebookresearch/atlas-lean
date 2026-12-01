/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.BetaCoalescent
public import Domains.Biology.PopulationGenetics.Coalescent.CanningsKingman
public import Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
public import Domains.Biology.PopulationGenetics.Coalescent.PoissonDirichletCoalescent
public import Domains.Biology.PopulationGenetics.Coalescent.SupercriticalSampling

/-!
# Coalescent limits of supercritical sampling with heavy-tailed potential offspring

In Schweinsberg's supercritical sampling model (`SupercriticalSampling.supercriticalSampling`),
the `N` individuals of a haploid population produce i.i.d. numbers `X_1, …, X_N` of potential
offspring, `S_N = X_1 + ⋯ + X_N`; if `S_N ≥ N`, then `N` of the potential offspring, sampled
uniformly without replacement, form the next generation, and otherwise the population is
unchanged. When `E X_1 > 1` and `x ^ α P(X_1 ≥ x) → C > 0`, Schweinsberg (2003, Theorem 4)
identifies the limit of the genealogy of a sample of `n` individuals, on the time scale
`⌊t / c_N⌋` given by the probability `c_N` that two individuals have the same parent:
Kingman's coalescent for `α ≥ 2`, the Beta(2 - α, α)-coalescent for `1 ≤ α < 2`, and, with time
measured in generations, the discrete-time Poisson–Dirichlet(α, 0)-coalescent, which has
simultaneous multiple mergers, for `0 < α < 1`. Divided by `1`, `log N`, `N ^ (α - 1)`,
`N / log N` or `N` according to `α`, `1 / c_N` has a positive limit, as displayed in Eldon (2026,
Eq. (15)); these are limits, stronger than the order of magnitude `1 / c_N ≍ f(N)`. Schweinsberg
proves them for `α < 1`, where `c_N → 1 - α` (proof of Theorem 4(d), p. 137), for `α = 1`
(Lemma 16) and for `1 < α < 2` (Lemma 13); for `α = 2` and `α > 2` he proves only the lower
bounds of Lemma 6, Eq. (18), and Lemma 10. Finally `c_N ∼ N E[(X_1)_2 / S_N ^ 2 · 1{S_N ≥ N}]`
(Lemma 6).

The ancestral partition of the sample is the Markov chain with one-generation transition matrix
`CanningsKingman.ancestralMatrix`, and the convergence is that of the finite-dimensional
distributions (`CanningsKingman.chainFDD`), as in `CanningsKingman.MohleSagitov.tendsto_chainFDD`.
The limits are given by `CanningsKingman.kingmanFDD`, `LambdaPartitionCoalescent.lambdaFDD` with
`BetaCoalescent.betaLambda α`, and `chainFDD` of `PoissonDirichletCoalescent.transitionMatrix α n`.

Sources: J. Schweinsberg, "Coalescent processes obtained from supercritical Galton–Watson
processes", Stochastic Process. Appl. 106 (2003), 107–139, doi:10.1016/S0304-4149(03)00028-0,
Theorem 4 with its proof and Lemmas 6, 10, 13 and 16; B. Eldon, "Gene genealogies in haploid
populations evolving according to sweepstakes reproduction", Bull. Math. Biol. 88 (2026),
article 166, doi:10.1007/s11538-026-01736-x, numbered as in the preprint arXiv:2601.09537v2:
Definitions 2.2, 2.4, 2.6 and 2.8, Eqs. (12) and (14), Theorem 2.9 with Eqs. (15) and (16).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace WantedExt.Biology.PopulationGenetics.Coalescent.SupercriticalSamplingWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Cannings CanningsModel CanningsKingman PartitionCoalescent
open Domains.Biology.PopulationGenetics.Coalescent
open SupercriticalSampling

/-- **Coalescent limits of supercritical sampling with heavy-tailed potential offspring**
(Schweinsberg 2003, Theorem 4 and Lemmas 6, 13 and 16; Eldon 2026, Theorem 2.9). In
Schweinsberg's supercritical sampling model `supercriticalSampling p N`, the `N` individuals of
each generation have i.i.d. numbers `X_1, …, X_N` of potential offspring with law `p`
(`offspringLaw p N`), `S_N = X_1 + ⋯ + X_N`; if `S_N ≥ N`, then `N` of the potential offspring,
sampled uniformly at random without replacement, form the next generation, and otherwise the
population is unchanged. Let `c_N` (`CanningsModel.coalProb`) be the probability that two given
individuals of a generation have the same parent. For a sample of `n` individuals, the ancestral
partition (two individuals in one block when they have the same ancestor) is the Markov chain
with one-generation transition matrix `ancestralMatrix (supercriticalSampling p N) n`, started
from the partition into singletons `⊥` at generation `0`; `chainFDD` gives its
finite-dimensional distributions at given generations. Assume that `E X_1 > 1`, the mean
`∑' k, k p(k)` being read in `[0, ∞]` (it is infinite for `α ≤ 1`), and that
`x ^ α P(X_1 ≥ x) → C` as `x → ∞`, for some `α > 0` and `C > 0`. Then, as `N → ∞`:

1. if `α ≥ 2`, the ancestral process observed at the generations `⌊t i / c_N⌋`, for times
   `0 ≤ t 0 ≤ ⋯ ≤ t k`, has finite-dimensional distributions converging to those of Kingman's
   `n`-coalescent, started from singletons, at the times `t i` (`kingmanFDD`);
2. if `1 ≤ α < 2`, they converge to those of the Beta(2 - α, α)-coalescent, the Λ-coalescent
   whose measure `Λ = BetaCoalescent.betaLambda α` has density
   `x ^ (1 - α) (1 - x) ^ (α - 1) / B(2 - α, α)` on `[0, 1]`
   (`LambdaPartitionCoalescent.lambdaFDD`; the finiteness instance it needs always holds here, as
   `betaLambda α` is a probability measure for `0 < α < 2`);
3. if `α < 1`, with time measured in generations, the ancestral process observed at the
   generations `m 0 ≤ ⋯ ≤ m k` has finite-dimensional distributions converging to those of the
   discrete-time Poisson–Dirichlet(α, 0)-coalescent, which has simultaneous multiple mergers,
   started from singletons, at the same generations
   (`PoissonDirichletCoalescent.transitionMatrix`, Eldon's Definition 2.6 and Eq. (12));
4. there is `c > 0` such that `1 / c_N` divided by `1`, `log N`, `N ^ (α - 1)`, `N / log N` or
   `N` converges to `c`, according as `α < 1`, `α = 1`, `1 < α < 2`, `α = 2` or `α > 2`: the
   limits displayed in Eldon's Eq. (15). These are limits, stronger than the order of magnitude
   `1 / c_N ≍ f(N)`. Schweinsberg proves them for `α < 1`, where `c_N → 1 - α` (proof of
   Theorem 4(d), p. 137), for `α = 1` (Lemma 16) and for `1 < α < 2` (Lemma 13); for `α = 2`
   and `α > 2` he proves only the lower bounds of Lemma 6, Eq. (18), and Lemma 10;
5. `c_N ∼ N E[(X_1)_2 / S_N ^ 2 · 1{S_N ≥ N}]`, with `(x)_2 = x (x - 1)` (`Nat.descFactorial`)
   and the expectation under `offspringLaw p N`: the ratio of the two sides tends to `1`. The
   right side is written `E[∑_i (X_i)_2 / S_N ^ 2 · 1{S_N ≥ N}]`, which is the same, as the
   `X_i` are i.i.d. and `S_N` is symmetric in them.

The time scale of part 3 is the source's: the limit holds "with time measured in generations"
(Eldon 2026, the paragraph before Theorem 2.9), and `c_N` tends to a positive limit there
(part 4). For `N < n` the sample does not fit in the population and the rows of the ancestral
matrix of partitions with more than `N` blocks are those of the identity; where `c_N = 0`, as for
`N ≤ 1`, `⌊t / c_N⌋ = 0`; `x / 0 = 0` and `Real.log 0 = 0`. These concern finitely many `N` and
do not affect the limits.

Sources: J. Schweinsberg, Stochastic Process. Appl. 106 (2003), 107–139: Theorem 4 (parts 1–3);
for part 4, the proof of Theorem 4(d), p. 137 (`α < 1`), Lemma 16 (`α = 1`) and Lemma 13
(`1 < α < 2`), and for `α = 2` and `α > 2` only the lower bounds of Lemma 6, Eq. (18), and
Lemma 10; Lemma 6 and Eq. (17) (part 5). B. Eldon, Bull. Math. Biol. 88 (2026), article 166,
preprint arXiv:2601.09537v2: Theorem 2.9 (parts 1–3), Eq. (15) (part 4, every `α`), the display
after Eq. (16) (part 5), the model of Definition 2.8 and the tail condition Eq. (14). -/
theorem_wanted tendsto_chainFDD_supercriticalSampling (p : PMF ℕ) {α C : ℝ} (hα : 0 < α)
    (hC : 0 < C) (hmean : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * p k)
    (htail : Tendsto (fun x : ℝ => x ^ α * (p.toMeasure {k : ℕ | x ≤ k}).toReal) atTop
      (𝓝 C)) :
    (2 ≤ α → ∀ (n k : ℕ) (t : Fin (k + 1) → ℝ), 0 ≤ t 0 → Monotone t →
      ∀ x : Fin (k + 1) → SamplePartition n,
        Tendsto (fun N => chainFDD (ancestralMatrix (supercriticalSampling p N) n) ⊥
            (fun i => ⌊t i / (supercriticalSampling p N).coalProb⌋₊) x) atTop
          (𝓝 (kingmanFDD n t x))) ∧
    (1 ≤ α → α < 2 → ∀ [IsFiniteMeasure (BetaCoalescent.betaLambda α)]
      (n k : ℕ) (t : Fin (k + 1) → ℝ), 0 ≤ t 0 → Monotone t →
      ∀ x : Fin (k + 1) → SamplePartition n,
        Tendsto (fun N => chainFDD (ancestralMatrix (supercriticalSampling p N) n) ⊥
            (fun i => ⌊t i / (supercriticalSampling p N).coalProb⌋₊) x) atTop
          (𝓝 (LambdaPartitionCoalescent.lambdaFDD (BetaCoalescent.betaLambda α) n t x))) ∧
    (α < 1 → ∀ (n k : ℕ) (m : Fin (k + 1) → ℕ), Monotone m →
      ∀ x : Fin (k + 1) → SamplePartition n,
        Tendsto (fun N => chainFDD (ancestralMatrix (supercriticalSampling p N) n) ⊥ m x) atTop
          (𝓝 (chainFDD (PoissonDirichletCoalescent.transitionMatrix α n) ⊥ m x))) ∧
    (α < 1 → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun N => ((supercriticalSampling p N).coalProb)⁻¹) atTop (𝓝 c)) ∧
    (α = 1 → ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
      ((supercriticalSampling p N).coalProb)⁻¹ / Real.log N) atTop (𝓝 c)) ∧
    (1 < α → α < 2 → ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
      ((supercriticalSampling p N).coalProb)⁻¹ / (N : ℝ) ^ (α - 1)) atTop (𝓝 c)) ∧
    (α = 2 → ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
      ((supercriticalSampling p N).coalProb)⁻¹ / (N / Real.log N)) atTop (𝓝 c)) ∧
    (2 < α → ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
      ((supercriticalSampling p N).coalProb)⁻¹ / N) atTop (𝓝 c)) ∧
    Tendsto (fun N : ℕ => (supercriticalSampling p N).coalProb /
        (offspringLaw p N).expect fun x =>
          (∑ i, ((x i).descFactorial 2 : ℝ)) / ((∑ i, x i : ℕ) : ℝ) ^ 2 *
            if N ≤ ∑ i, x i then 1 else 0)
      atTop (𝓝 1)

end WantedExt.Biology.PopulationGenetics.Coalescent.SupercriticalSamplingWanted
