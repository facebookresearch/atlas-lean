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

In the supercritical sampling model (`SupercriticalSampling.supercriticalSampling`), the `N`
individuals of a haploid population produce i.i.d. numbers `X_1, …, X_N` of potential offspring,
`S_N = X_1 + ⋯ + X_N`; if `S_N ≥ N`, then `N` of the potential offspring, sampled uniformly
without replacement, form the next generation (Schweinsberg 2003, Section 1.3), and otherwise
the population is unchanged (Eldon 2026, Definition 2.8; Schweinsberg leaves this case
arbitrary, which by his Lemma 5 does not affect his results when `E X_1 > 1`). When `E X_1 > 1`
and `x ^ α P(X_1 ≥ x) → C > 0`, Schweinsberg (2003, Theorem 4) identifies the limit of the
genealogy of a sample of `n` individuals, on the time scale `⌊t / c_N⌋` given by the probability
`c_N` that two individuals have the same parent: Kingman's coalescent for `α ≥ 2`, the
Beta(2 - α, α)-coalescent for `1 ≤ α < 2`, and, with time measured in generations
(Theorem 4(d)), the discrete-time Poisson–Dirichlet(α, 0)-coalescent, which has simultaneous
multiple mergers, for `0 < α < 1`. For `α < 2` Schweinsberg proves the order of `c_N` as a limit:
`c_N → 1 - α` for `α < 1` (proof of Theorem 4(d), p. 137), `(log N) c_N → 1` for `α = 1`
(Lemma 16) and `N ^ (α - 1) c_N` has a positive limit for `1 < α < 2` (Lemma 13). For `α > 2`,
N. Berestycki's survey states without proof that `c_N ∼ c / N` for some `c > 0` (*Recent progress
in coalescent theory*, Ensaios Matemáticos 16 (2009), Section 3.2.1, proof of Theorem 3.8,
Case 1), and Schweinsberg proves the lower bound `c_N ≥ A / N` (Lemma 6, Eq. (18)). For
`α = 2` Schweinsberg proves only the lower bound `c_N ≥ A log N / N` (Lemma 10). Eldon (2026,
Eq. (15)) displays limits for `α = 2` and `α > 2` too, but cites only Theorem 4(d) and Lemmas 13
and 16, which do not cover them. Finally `c_N ∼ N E[(X_1)_2 / S_N ^ 2 · 1{S_N ≥ N}]` (Lemma 6,
Eq. (17)).

The ancestral partition of the sample is the Markov chain with one-generation transition matrix
`CanningsKingman.ancestralMatrix`, and the convergence is that of the finite-dimensional
distributions (`CanningsKingman.chainFDD`), as in `CanningsKingman.MohleSagitov.tendsto_chainFDD`.
The limits are given by `CanningsKingman.kingmanFDD`, `LambdaPartitionCoalescent.lambdaFDD` with
`BetaCoalescent.betaLambda α`, and `chainFDD` of `PoissonDirichletCoalescent.transitionMatrix α n`.

Sources: J. Schweinsberg, "Coalescent processes obtained from supercritical Galton–Watson
processes", Stochastic Process. Appl. 106 (2003), 107–139, doi:10.1016/S0304-4149(03)00028-0,
Section 1.3, Theorem 4 with its proof, Lemmas 5, 6, 10, 13 and 16, and Eqs. (73) and (78);
B. Eldon, "Gene genealogies in haploid populations evolving according to sweepstakes
reproduction", Bull. Math. Biol. 88 (2026), article 166, doi:10.1007/s11538-026-01736-x,
numbered as in the preprint arXiv:2601.09537v2: Definitions 2.2, 2.4, 2.6 and 2.8, Eqs. (12) and
(14), Theorem 2.9 with Eq. (15) (for `α < 2`) and Eq. (16); N. Berestycki, "Recent progress in
coalescent theory", Ensaios Matemáticos 16 (2009), arXiv:0909.3985v1, Section 3.2.1, proof of
Theorem 3.8, Case 1 (p. 82 of the preprint).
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
(Schweinsberg 2003, Theorem 4 and Lemmas 6, 10, 13 and 16; Eldon 2026, Theorem 2.9; Berestycki
2009, Section 3.2.1). In the supercritical sampling model `supercriticalSampling p N`, the `N`
individuals of each generation have i.i.d. numbers `X_1, …, X_N` of potential offspring with law
`p` (`offspringLaw p N`), `S_N = X_1 + ⋯ + X_N`; if `S_N ≥ N`, then `N` of the potential
offspring, sampled uniformly at random without replacement, form the next generation
(Schweinsberg 2003, Section 1.3), and otherwise the population is unchanged (Eldon 2026,
Definition 2.8; Schweinsberg leaves this case arbitrary, p. 113, which by his Lemma 5 does not
affect his results when `E X_1 > 1`). Let `c_N` (`CanningsModel.coalProb`) be the probability
that two given individuals of a generation have the same parent. For a sample of `n`
individuals, the ancestral partition (two individuals in one block when they have the same
ancestor) is the Markov chain with one-generation transition matrix
`ancestralMatrix (supercriticalSampling p N) n`, started from the partition into singletons `⊥`
at generation `0`; `chainFDD` gives its finite-dimensional distributions at given generations.
Assume that `E X_1 > 1`, the mean `∑' k, k p(k)` being read in `[0, ∞]` (it is infinite for
`α ≤ 1`), and that `x ^ α P(X_1 ≥ x) → C` as `x → ∞`, for some `α > 0` and `C > 0`. Then, as
`N → ∞`:

1. if `α ≥ 2`, the ancestral process observed at the generations `⌊t i / c_N⌋`, for times
   `0 ≤ t 0 ≤ ⋯ ≤ t k`, has finite-dimensional distributions converging to those of Kingman's
   `n`-coalescent, started from singletons, at the times `t i` (`kingmanFDD`);
2. if `1 ≤ α < 2`, they converge to those of the Beta(2 - α, α)-coalescent, the Λ-coalescent
   whose measure `Λ = BetaCoalescent.betaLambda α` has density
   `x ^ (1 - α) (1 - x) ^ (α - 1) / B(2 - α, α)` on `[0, 1]`
   (`LambdaPartitionCoalescent.lambdaFDD`; the finiteness instance it needs holds for these `α`,
   as `betaLambda α` is a probability measure for `0 < α < 2`);
3. if `α < 1`, with time measured in generations, the ancestral process observed at the
   generations `m 0 ≤ ⋯ ≤ m k` has finite-dimensional distributions converging to those of the
   discrete-time Poisson–Dirichlet(α, 0)-coalescent, which has simultaneous multiple mergers,
   started from singletons, at the same generations
   (`PoissonDirichletCoalescent.transitionMatrix`: Schweinsberg's Eqs. (73) and (78), Eldon's
   Definition 2.6 and Eq. (12); Schweinsberg's Eqs. (13) and (79) misprint its factor);
4. on the order of `c_N`: for `α < 1`, `1 / c_N` converges to some `c > 0` (Schweinsberg finds
   `c_N → 1 - α`, proof of Theorem 4(d), p. 137); for `α = 1`, `(1 / c_N) / log N` converges to
   some `c > 0` (`(log N) c_N → 1`, Lemma 16); for `1 < α < 2`, `(1 / c_N) / N ^ (α - 1)`
   converges to some `c > 0` (`N ^ (α - 1) c_N → C α μ ^ (-α) B(2 - α, α)` with `μ = E X_1`,
   Lemma 13); for `α = 2`, there is `A > 0` with `c_N ≥ A log N / N` for all `N ≥ 2` (Lemma 10);
   for `α > 2`, `(1 / c_N) / N` converges to some `c > 0` (Berestycki's survey states
   `c_N ∼ c / N` without proof, Section 3.2.1, proof of Theorem 3.8, Case 1), and there is
   `A > 0` with `c_N ≥ A / N` for all `N ≥ 2` (Schweinsberg proves this bound, Lemma 6, Eq. (18),
   which needs only `E X_1 > 1`);
5. `c_N ∼ N E[(X_1)_2 / S_N ^ 2 · 1{S_N ≥ N}]`, with `(x)_2 = x (x - 1)` (`Nat.descFactorial`)
   and the expectation under `offspringLaw p N`: the ratio of the two sides tends to `1`. The
   right side is written `E[∑_i (X_i)_2 / S_N ^ 2 · 1{S_N ≥ N}]`, which is the same, as the
   `X_i` are i.i.d. and `S_N` is symmetric in them.

Part 4 states what the sources state. For `α < 2` Schweinsberg proves the limits, which imply the
order of magnitude `1 / c_N ≍ 1`, `log N` or `N ^ (α - 1)`. For `α > 2` Berestycki's survey
states the limit, which implies `1 / c_N ≍ N`, without proof, and Schweinsberg proves the lower
bound `c_N ≥ A / N`. For `α = 2` Schweinsberg proves only the lower bound `c_N ≥ A log N / N`,
which bounds `1 / c_N` above by a multiple of `N / log N`: half of the order of magnitude
`1 / c_N ≍ N / log N`. Eldon's Eq. (15) displays a limit for `α = 2` too, but cites only
Schweinsberg's Theorem 4(d) and Lemmas 13 and 16, which do not cover it.
Schweinsberg's "for all `N`" in Lemmas 6 and 10 becomes "for all `N ≥ 2`", where his
`c_N = E[(ν_1)_2] / (N - 1)` is defined (`coalProb` is `0` for `N ≤ 1`); his Lemma 10 asserts "a
constant `A_3`", positive by its proof.

The time scale of part 3 is the source's: Schweinsberg's Theorem 4(d) states the convergence of
the processes indexed by generations, Eldon writes "with time measured in generations" (the
paragraph before Theorem 2.9), and `c_N → 1 - α` there (part 4). For `N < n` the sample does not
fit in the population and the rows of the ancestral matrix of partitions with more than `N`
blocks are those of the identity; where `c_N = 0`, as for `N ≤ 1`, `⌊t / c_N⌋ = 0`; `x / 0 = 0`
and `Real.log 0 = 0`. These concern finitely many `N` and do not affect the limits.

Sources: J. Schweinsberg, Stochastic Process. Appl. 106 (2003), 107–139: the model of
Section 1.3, with Eqs. (10) and (11) and, for `S_N < N`, p. 113 and Lemma 5; Theorem 4(a)–(c)
(parts 1 and 2) and 4(d) (part 3), with the transition probabilities of Eqs. (73) and (78); for
part 4, the proof of Theorem 4(d), p. 137 (`α < 1`), Lemma 16 (`α = 1`), Lemma 13
(`1 < α < 2`), Lemma 10 (`α = 2`) and Lemma 6, Eq. (18) (the bound for `α > 2`); Lemma 6,
Eq. (17) (part 5). B. Eldon, Bull. Math. Biol. 88 (2026), article 166, preprint
arXiv:2601.09537v2: the model of Definition 2.8 and the tail condition Eq. (14), Theorem 2.9
(parts 1–3), Definition 2.6 and Eq. (12) (part 3), Eq. (15) for `α < 2` (part 4), the display
after Eq. (16) (part 5). N. Berestycki, Ensaios Matemáticos 16 (2009), arXiv:0909.3985v1,
Section 3.2.1, proof of Theorem 3.8, Case 1, p. 82 of the preprint (the limit for `α > 2` in
part 4). -/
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
    (α = 2 → ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N →
      A * Real.log N / N ≤ (supercriticalSampling p N).coalProb) ∧
    (2 < α → ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
      ((supercriticalSampling p N).coalProb)⁻¹ / N) atTop (𝓝 c)) ∧
    (2 < α → ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → A / N ≤ (supercriticalSampling p N).coalProb) ∧
    Tendsto (fun N : ℕ => (supercriticalSampling p N).coalProb /
        (offspringLaw p N).expect fun x =>
          (∑ i, ((x i).descFactorial 2 : ℝ)) / ((∑ i, x i : ℕ) : ℝ) ^ 2 *
            if N ≤ ∑ i, x i then 1 else 0)
      atTop (𝓝 1)

end WantedExt.Biology.PopulationGenetics.Coalescent.SupercriticalSamplingWanted
