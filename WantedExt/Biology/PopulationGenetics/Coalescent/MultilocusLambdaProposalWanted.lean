/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambdaSampling

/-!
# Optimal and trunk-based proposals for multilocus Λ-coalescent likelihoods

The exact proposal, homogeneous CSD factorization and trunk approximation come from Koskela,
Jenkins and Spanò, *Computational inference beyond Kingman's coalescent*, J. Appl. Probab. 52
(2015), 519–537, doi:10.1239/jap/1437658613, Theorem 2.1, Remark 2.1 and Proposition 3.1
(arXiv:1311.5699, Theorem 1, Remark 1 and Proposition 1). The trunk statement counts the Kingman
atom only once with the full Pitman merger rates. The separate generator-based approximation,
products of approximate conditionals for whole samples, and simultaneous mergers are not used.
-/

@[expose] public section

open Finset Matrix MeasureTheory unitInterval

namespace Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambda

variable {L : Type*} {E : L → Type*} [Fintype L] [DecidableEq L]
  [∀ l, Fintype (E l)] [∀ l, DecidableEq (E l)]

/-- **Optimal finite-sites multilocus Λ-coalescent proposal** (Koskela–Jenkins–Spanò,
Theorem 2.1). Suppose the ordered sample laws are stationary under forward lookdown dynamics,
`Λ ≠ 0`, and the current sample has at least two lineages and positive ordered likelihood.
Then the CSD weights define a probability distribution on labelled backward events after
normalization by the total mutation-plus-merger rate. The weights are:

* for mutation to a present haplotype `h` from allele `a` at locus `l`, remove one copy of `h`
  to obtain `n₀`. The weight is `n h * θ_l * P_l[a,h_l]` times the conditional probability ratio
  `π(e_(update h l a) | n₀) / π(e_h | n₀)`;
* for a merger of `k ≥ 2` among copies of `h`, the weight is
  `choose (n h) k * λ_(sampleSize n,k) / π((k-1)e_h | n - (k-1)e_h)`.

These are event probabilities: when several labels yield the same predecessor their masses are
added. The probability law on complete finite histories is the target ancestral mass divided by
the ordered likelihood of the observation. Thus the importance weight (target mass divided by
proposal probability) equals the likelihood on every history with positive proposal probability;
the estimator has zero variance. The complete history law includes the
case of zero target mass, rather than imposing a full-support mutation model. Rates include
mutation events that can leave the allele unchanged. -/
theorem_wanted optimalProposal_zeroVariance (Λ : Measure I) [IsFiniteMeasure Λ]
    (M : MutationModel E) (μ : ProbabilityMeasure (frequencyVectors E))
    (hstat : IsLookdownStationary Λ M μ) (hΛ : Λ ≠ 0) (n : Counts E)
    (hn : 1 < sampleSize n) (hpos : 0 < orderedLikelihood μ n) :
    (∀ e, 0 ≤ exactProposal Λ M μ n e) ∧
    (∑ e ∈ (univ : Finset (Haplotype E × (Σ l, E l))),
        exactProposal Λ M μ n (Sum.inl e)) +
      (∑ h, ∑ k ∈ Icc 2 (n h), exactProposal Λ M μ n (Sum.inr (h, k))) = 1 ∧
    (∀ es, 0 ≤ historyProposal Λ M μ n es) ∧
    Summable (historyProposal Λ M μ n) ∧ (∑' es, historyProposal Λ M μ n es) = 1 ∧
    ∀ es, historyWeight Λ M μ n es = orderedLikelihood μ n * historyProposal Λ M μ n es

/-- **Homogeneous conditional sampling factorization** (Koskela–Jenkins–Spanò, Remark 2.1).
For `k` further copies of `h`, the multivariate conditional probability is the product of the
univariate CSDs given successively enlarged samples `n + j e_h`, `0 ≤ j < k`. There is only
one ordering of these identical extra types, so no averaging is needed. Conditioning on an
impossible prefix evaluates to zero by convention; the joint probability is then zero as well. -/
theorem_wanted csd_copies_eq_repeatedCsd (μ : ProbabilityMeasure (frequencyVectors E))
    (n : Counts E) (h : Haplotype E) (k : ℕ) (hpos : 0 < orderedLikelihood μ n) :
    csd μ (copies h k) n = repeatedCsd (fun m g => csd μ (copies g 1) m) n h k

/-- **Trunk approximation for the finite multilocus Λ-coalescent** (Koskela–Jenkins–Spanò,
Definition 3.3 and Proposition 3.1). For a nonempty sample and positive reset rate `α`, the
extra-lineage absorption distribution `p = trunkCsd Λ M n` is the unique stationary probability
vector of the mutation-or-reset chain. It solves the linear balance equations

`(θ + α) p h = ∑ l, θ_l * ∑ a, P_l[a,h_l] * p (update h l a) + α * n_h / n`.

Here `α = λ_(n+1)/(n+1)` with `λ_(n+1)` the total full Pitman merger rate. The separate
`n Λ({0}) / 2` term printed in Proposition 3.1 is the atom contribution when the sum uses only
rates from Λ restricted to `(0,1]`; it must not be added to a sum using full rates.
At `Λ = δ₀`, `trunkRate_dirac_zero` gives `α = n / 2`, so the transition is the
Stephens–Donnelly mutation-or-copy chain in the unit pairwise-merger convention. -/
theorem_wanted trunkCsd_stationary_balance (Λ : Measure I) [IsFiniteMeasure Λ]
    (M : MutationModel E) (n : Counts E) (hn : 0 < sampleSize n) (hα : 0 < trunkRate Λ n) :
    let p := trunkCsd Λ M n
    let P := trunkTransition Λ M n
    P ∈ rowStochastic ℝ (Haplotype E) ∧
    p ∈ frequencyVectors E ∧ p ᵥ* P = p ∧
    (∀ q ∈ frequencyVectors E, q ᵥ* P = q → q = p) ∧
    ∀ h, (M.totalRate + trunkRate Λ n) * p h =
      (∑ l, (M.rate l : ℝ) * ∑ a : E l, M.transition l a (h l) * p (Function.update h l a)) +
        trunkRate Λ n * trunkFrequencies n h

end Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambda
