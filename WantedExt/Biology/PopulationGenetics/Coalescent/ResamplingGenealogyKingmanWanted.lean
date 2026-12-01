/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy
public import Mathlib.Basic.Real.ENatENNReal

/-!
# Kingman limit of genealogies of weighted resampling particle systems

Koskela, Jenkins, Johansen and Spanò (2020) trace the genealogy of `n` particles of an interacting
particle system with `N` particles per generation, such as sequential Monte Carlo with resampling,
back in time. Their model and notation are in
`Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy`: the random parent maps of the
successive generations, the genealogy `G_m^{(n,N)}` (`genealogy`), the pair-merger probability
`c_N` (`pairMergerProb`), the multiple-merger bound `D_N` (`multipleMergerBound`), the random time
change `τ_N` (`timeChange`) and the standing assumption in the form their proof uses
(`RandomAssignment`). Their Theorem 1, in the form its proof gives: under that assumption and four
moment conditions on the offspring counts, the time-changed genealogy `(G_{τ_N(t)}^{(n,N)})_{t ≥ 0}`
converges to Kingman's `n`-coalescent in the sense of finite-dimensional distributions as `N → ∞`
(`tendsto_fdd_genealogy_timeChange`). The genealogies need not be Markov: the offspring counts may
depend on the whole history of the system.

The limit is Kingman's partition-valued `n`-coalescent started from the partition into
singletons, through its finite-dimensional distributions `CanningsKingman.kingmanFDD`, built from
the rate matrix `PartitionCoalescent.partitionRate`; the same object is the limit of Cannings
genealogies under the Möhle–Sagitov conditions (`CanningsKingman.MohleSagitov.tendsto_chainFDD`).

The source states its standing assumption for each generation separately: given the offspring
counts `ν_t`, the parental index vector `a_t` is uniform over the vectors with these counts. Its
proof uses the assumption given the offspring counts of all the generations at once, with the
parental index vectors of distinct generations independent: the first display of the proof writes
the finite-dimensional distributions as expectations of products of the transition matrices given
the offspring counts. `RandomAssignment` is that form, which is strictly stronger. The statement
for each generation alone does not give the theorem. Take independent Wright–Fisher offspring
counts, which satisfy the four conditions, and a sample of `n ≥ 2` particles. A joint law of the
parent maps can make each of them uniform given its own offspring counts and yet, from the second
step on, give distinct parents to the ancestral lineages of the sample whenever the counts allow
it. For each fixed `t`, with probability tending to `1` those lineages then do not merge between
the first step and generation `τ_N(t)`: the first step merges two of them with probability at most
`n (n - 1) / (2 N)`, a step in which fewer than `n` parents have children has probability at most
`N ^ (n - 1) ((n - 1) / N) ^ N`, and condition 4 bounds `E[τ_N(t)]` by a constant times `N`, so
Markov's inequality and a union bound over the steps conclude. Hence `G_{τ_N(t)}^{(n,N)}` tends to
the partition into singletons, and for `t > 0` the limit is not Kingman's coalescent. (In this
system, which runs for infinitely many generations, the lineages do merge eventually, almost
surely.) Rubenthaler (2023) gives a counterexample to the transition formula of the source's proof
for sequential Monte Carlo, and the source's authors (Koskela, Jenkins, Johansen and Spanò 2024,
Section 1) state that the formula is incorrect in general: it holds when fitness is not inherited,
but not when it is.

`RandomAssignment` fails in general when fitness is inherited, as in sequential Monte Carlo. So the
source's Corollary 1, the convergence for sequential Monte Carlo with multinomial resampling under
bounded potentials and mixing kernels, does not follow from this theorem. Koskela, Jenkins,
Johansen and Spanò (2024, Theorem 1 and Proposition 1) prove that the genealogies of sequential
Monte Carlo with multinomial resampling converge to Kingman's coalescent under a strong mixing
condition, with a time change built from merger probabilities given the particle locations.

Source: J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, "Asymptotic genealogies of
interacting particle systems with an application to sequential Monte Carlo", Ann. Statist. 48
(2020), 560–583, Section 2 and Theorem 1; erratum, Ann. Statist. 50 (2022), 2467–2468. Numbering of
the preprint arXiv:1804.01811v7, its latest version. On the transition formula of its proof:
S. Rubenthaler, "Counterexample to a transition probability formula for the ancestral process",
preprint arXiv:2305.03560 (2023); J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò,
"Genealogical processes of sequential Monte Carlo methods and other non-neutral population models
under rapid mutation", preprint arXiv:2406.16465v3, Section 1.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace WantedExt.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingmanWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.CanningsKingman
open Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy

/-- **Kingman limit of genealogies of weighted resampling particle systems** (Koskela, Jenkins,
Johansen and Spanò 2020, Theorem 1, with the standing assumption in the form its proof uses). For
each `N`, let `A N` be the random parent maps of an interacting particle system with `N` particles
per generation, on a probability space `(Ω, μ)`: `A N ω r j` is the parent in generation `r + 1` of
particle `j` of generation `r`, generations being labelled backwards in time from the last one,
`0`, and the system running for infinitely many generations. Assume that `A N` is measurable and
satisfies the standing assumption `RandomAssignment μ (A N)`: given the offspring counts of all the
generations, the parental index vectors of distinct generations are independent, each uniform over
the vectors with its offspring counts.

Write `c_N(r)` and `D_N(r)` for the source's pair-merger probability and multiple-merger bound of
generation `r ≥ 1`, which are `pairMergerProb (A N ω (r - 1))` and
`multipleMergerBound (A N ω (r - 1))`, read from the parent map of the step from generation
`r - 1` to generation `r`, and `τ_N` for the time change `timeChange (A N ω)`; the sums
`∑_{r = τ_N(s) + 1}^{τ_N(t)}` are `windowSum` over the steps from generation `τ_N(s)` to
generation `τ_N(t)`. Suppose that, for all `0 ≤ s < t`, as `N → ∞`:

1. `E[∑_{r = τ_N(s) + 1}^{τ_N(t)} D_N(r)] → 0`;
2. `E[c_N(r)] → 0` for every generation `r ≥ 1`;
3. `E[∑_{r = τ_N(s) + 1}^{τ_N(t)} c_N(r)²] → 0`;
4. there is a constant `C = C_{t,s} > 0`, independent of `N`, with `E[τ_N(t) - τ_N(s)] ≤ C N`.

Then for every sample size `n`, all times `0 ≤ t_0 ≤ t_1 ≤ ⋯ ≤ t_k` and partitions
`x_0, …, x_k` of the sample `{0, …, n - 1}`, the probability that the genealogy
`G_{τ_N(t_i)}^{(n,N)}` (`genealogy n (A N ω)`) of the first `n` particles of generation `0` is `x_i`
for every `i` converges to `kingmanFDD n t x`, the probability that Kingman's `n`-coalescent,
started from the partition into singletons, is at `x_i` at time `t_i` for every `i`. That is,
`(G_{τ_N(t)}^{(n,N)})_{t ≥ 0}` converges to Kingman's `n`-coalescent in the sense of
finite-dimensional distributions.

Expectations are lower Lebesgue integrals of the nonnegative quantities, so an infinite expectation
violates conditions 1, 3 and 4; the difference of condition 4 is taken in `ℕ∞`. Condition 4 is
required for all large `N`, which is all the limit can see. Condition 4 with `s = 0` makes
`τ_N(t)` finite almost surely for large `N`, so the value `ENat.toNat ⊤ = 0` read where it is
infinite does not affect the probabilities. The formula of `τ_N(t)` gives `τ_N(0) = 1`, so at
`t_0 = 0` the conclusion concerns `G_1`. For `N < n` the sample does not fit and `genealogy` returns
the partition into singletons by convention.

Background, not part of the statement. Random assignment given all the offspring counts is the form
of the standing assumption that the source's proof uses. It is strictly stronger than the source's
statement for each generation separately, which does not give the conclusion, and it fails in
general when fitness is inherited, as in sequential Monte Carlo (Rubenthaler 2023; Koskela, Jenkins,
Johansen and Spanò 2024, Section 1), so the theorem does not give the source's Corollary 1. The
source writes the formula of `τ_N(t)` for `t > 0`; with `τ_N(0) = 1`, the sums of conditions 1 and 3
at `s = 0` leave out generation `1`, which condition 2 controls (`D_N ≤ c_N` and `c_N² ≤ c_N`).

Source: J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, "Asymptotic genealogies of
interacting particle systems with an application to sequential Monte Carlo", Ann. Statist. 48
(2020), 560–583, Theorem 1, with the standing assumption and the definitions of `c_N`, `D_N` and
`τ_N` from Section 2; erratum, Ann. Statist. 50 (2022), 2467–2468. Numbering of the preprint
arXiv:1804.01811v7. On the standing assumption: S. Rubenthaler, preprint arXiv:2305.03560 (2023);
J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, preprint arXiv:2406.16465v3, Section 1. -/
theorem_wanted tendsto_fdd_genealogy_timeChange {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : (N : ℕ) → Ω → ℕ → Fin N → Fin N)
    (hA : ∀ N, Measurable (A N)) (hRA : ∀ N, RandomAssignment μ (A N))
    (hD : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (multipleMergerBound (A N ω r)))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ) atTop (𝓝 0))
    (hc : ∀ r : ℕ, Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal (pairMergerProb (A N ω r)) ∂μ)
      atTop (𝓝 0))
    (hc2 : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (pairMergerProb (A N ω r) ^ 2))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ) atTop (𝓝 0))
    (hτ : ∀ s t : ℝ, 0 ≤ s → s < t → ∃ C > 0, ∀ᶠ N in atTop,
      ∫⁻ ω, ((timeChange (A N ω) t - timeChange (A N ω) s : ℕ∞) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (C * N))
    (n : ℕ) {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) :
    Tendsto (fun N => μ.real
        {ω | ∀ i, genealogy n (A N ω) (timeChange (A N ω) (t i)).toNat = x i})
      atTop (𝓝 (kingmanFDD n t x))

end WantedExt.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingmanWanted
