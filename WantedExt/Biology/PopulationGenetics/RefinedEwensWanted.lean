/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultiClassWrightFisher
public import Domains.Biology.PopulationGenetics.RefinedEwens
public import MathlibExt.Probability.MultiplePoissonDirichlet
public import Mathlib.Probability.UniformOn

/-!
# The refined Ewens sampling formula for multiple mutation classes

Strahov (2026) refines the Ewens sampling formula for the infinitely-many-alleles model in which
the alleles fall into `k` classes, a mutation creating a new allele of class `l` with probability
`μ_l = θ_l / (4N)` per gene and per generation in a Wright–Fisher population of `2N` genes.
The deferred statement gathers his Theorem 1.1 (the limit law of the allelic composition of a
sample as `N → ∞`, `refinedEwensConfigProb`), Proposition 5.1 (forgetting the classes gives the
Ewens sampling formula with parameter `θ = θ_1 + ⋯ + θ_k`), Proposition 2.3 (the laws form a
multiple partition structure) and Proposition 4.1 (they are mixtures of multinomial sampling from
the multiple Poisson–Dirichlet law). The model is `MultiClassWrightFisher.wrightFisherKernel`;
the formula, the removal of a gene and multinomial sampling are in
`Domains.Biology.PopulationGenetics.RefinedEwens`, and the multiple Poisson–Dirichlet law is
`ProbabilityTheory.multiplePDMeasure`.

## References

* E. Strahov, *A refinement of the Ewens sampling formula*, Adv. in Appl. Math. 175 (2026),
  103043; arXiv:2403.05077v3, Theorem 1.1, Propositions 2.3, 4.1 and 5.1.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.RefinedEwensWanted

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.RefinedEwens
open Domains.Biology.PopulationGenetics.MultiClassWrightFisher
open MathlibExt.Biology.PopulationGenetics.Ewens

-- Items 2 and 3 are proved as `sum_refinedEwensProb_merge_eq` and
-- `sum_deleteProb_mul_refinedEwensProb` in `Domains.Biology.PopulationGenetics.RefinedEwens`;
-- the deferred content is items 1 and 4.
/-- **The refined Ewens sampling formula for multiple mutation classes** (Strahov 2026,
Theorem 1.1 and Propositions 5.1, 2.3 and 4.1). Let `k ≥ 1`, `θ_1, …, θ_k > 0` and
`θ = θ_1 + ⋯ + θ_k`.

1. (Theorem 1.1) Consider a Wright–Fisher population of `2N` genes in which each gene of each
   generation mutates to a new allele of class `l` with probability `μ_l = θ_l / (4N)`
   (`wrightFisherKernel (2 * N) μ`, time in generations; so `θ_l = 4Nμ_l`, and in units of
   `2N` generations mutations of class `l` fall on each lineage at rate `θ_l / 2`). Let `ν N` be,
   for every large `N`, a stationary law of the population (an invariant probability measure of
   the kernel), and draw `n` genes without replacement, uniformly and independently of the
   population (the uniform law on the injective maps `Fin n → Fin (2N)`).
   Let `A^{(l)}_{N,j}(n)` be the number of alleles of class `l` represented exactly `j` times in
   the sample (`MultiPartition.ofLabels`). Then for every matrix `a`, the probability that
   `A^{(l)}_{N,j}(n) = a l j` for every class `l` and every `1 ≤ j ≤ n` tends, as `N → ∞`, to
   `n! / (θ)_n · ∏_{l=1}^k ∏_{j=1}^n (θ_l / j) ^ {a l j} / (a l j)!` (`refinedEwensConfigProb`)
   if `∑_l ∑_{j=1}^n j a l j = n`, and to `0` otherwise, where
   `(θ)_n = θ (θ + 1) ⋯ (θ + n - 1)`. As the matrix takes countably many values and these limits
   sum to one, this is the convergence in distribution of the matrix, the limit law being
   `refinedEwensProb θ` written on matrices (`sum_refinedEwensProb_count_eq`).
2. (Proposition 5.1) Summing the limit law over the classes gives the Ewens sampling formula
   with parameter `θ`: for every partition `π` of `n`, the multiple partitions of `n` whose
   components have union `π` (`MultiPartition.merge`) have total weight `ewensProb θ π`.
3. (Proposition 2.3) The limit laws form a multiple partition structure: removing a uniformly
   chosen gene (`deleteProb`) from a sample of `n + 1` genes whose allelic composition has the
   law `refinedEwensProb θ` gives the law `refinedEwensProb θ` on the compositions of `n`
   genes.
4. (Proposition 4.1) The limit law is a mixture of multinomial sampling from the multiple
   Poisson–Dirichlet law `PD(θ_1, …, θ_k)` (`multiplePDMeasure`), under which almost every `x`
   is a family of nonnegative allele frequencies summing to one (`ae_multiplePDMeasure`): for
   every composition `Λ` of `n` genes, the probability `sampleProb x Λ` that `n` independent
   draws from the allele frequencies `x` have composition `Λ`, integrated over `x` with respect
   to `PD(θ_1, …, θ_k)`, is `refinedEwensProb θ Λ`. -/
theorem_wanted refined_ewens_sampling_formula {k : ℕ} [NeZero k] (θ : Fin k → ℝ)
    (hθ : ∀ l, 0 < θ l) :
    (∀ (n : ℕ) (ν : (N : ℕ) → Measure (Fin (2 * N) → Fin (2 * N) × Fin k)),
      (∀ᶠ N in atTop, IsProbabilityMeasure (ν N) ∧
        (wrightFisherKernel (2 * N) fun l => θ l / (4 * N)).Invariant (ν N)) →
      ∀ a : Fin k → ℕ → ℕ,
        Tendsto (fun N => ((ν N).prod
            (uniformOn {s : Fin n → Fin (2 * N) | Function.Injective s})).real
            {p | ∀ l, ∀ j ∈ Icc 1 n,
              (MultiPartition.ofLabels Prod.snd (p.1 ∘ p.2)).count l j = a l j})
          atTop (𝓝 (if ∑ l, ∑ j ∈ Icc 1 n, j * a l j = n then refinedEwensConfigProb θ n a
            else 0))) ∧
    (∀ (n : ℕ) (π : n.Partition),
      ∑ Λ : MultiPartition k n with Λ.merge = π, refinedEwensProb θ Λ =
        ewensProb (∑ l, θ l) π) ∧
    (∀ (n : ℕ) (Λ' : MultiPartition k n),
      ∑ Λ : MultiPartition k (n + 1), deleteProb Λ Λ' * refinedEwensProb θ Λ =
        refinedEwensProb θ Λ') ∧
    (∀ (n : ℕ) (Λ : MultiPartition k n),
      ∫⁻ x, sampleProb x Λ ∂multiplePDMeasure θ hθ = ENNReal.ofReal (refinedEwensProb θ Λ))

end WantedExt.Biology.PopulationGenetics.RefinedEwensWanted
