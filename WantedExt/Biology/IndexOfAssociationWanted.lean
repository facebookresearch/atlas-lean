/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.IndexOfAssociation

/-! # Standardized index of association as a partial statistic -/

@[expose] public section

namespace WantedExt.Biology.IndexOfAssociationWanted

open Finset Domains.Biology.PopulationGenetics.IndexOfAssociation
open MathlibExt.Probability.FiniteProbability

/-- Upper-tail permutation probability for the observed population mismatch variance.
Each locus is shuffled independently and uniformly among all permutations of the isolates;
ties are included. This is the exact finite null comparison underlying the permutation test.
Source: Haubold and Hudson (2000), https://doi.org/10.1093/bioinformatics/16.9.847. -/
noncomputable def permutationTailProbability {α : Type*} [DecidableEq α] {n l : ℕ}
    (x : Fin n → Fin l → α) : ℝ :=
  (#{σ : Fin l → Equiv.Perm (Fin n) |
      mismatchVariance x ≤ mismatchVariance (permuteAlleles x σ)} : ℝ) /
    (n.factorial : ℝ) ^ l

/-- **Standardized index of association.** For `n ≥ 2` haploid isolates typed at `l ≥ 2`
loci, `x a j` is the allele carried by isolate `a` at locus `j`. Reuse `alleleFreq x i j`
for the sample frequency `p_ij` and `geneDiversity x j` for the unbiased diversity
`h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)`, summing over `alleles x j`.
The `IsolatePair n` unordered distinct pairs number `M = n.choose 2`; `mismatchCount x`
counts differing loci, and `mismatchVariance x` is its population variance with divisor `M`.
The expected variance under linkage equilibrium is
`V_e = expectedMismatchVariance x = ∑_j h_j * (1 - h_j)`.

The wanted function returns `some ((V_D / V_e - 1) / (l - 1))` exactly when `V_e > 0`,
equivalently when some locus has `0 < h_j < 1`, and returns `none` when `V_e = 0`.
Positive defined values are equivalent to positive total covariance between distinct-locus
mismatch indicators, the multilocus association detected in clonal or structured populations.
Vanishing such covariances gives zero. Independent uniform locus-wise permutations preserve
diversity and `V_e`, give mean `V_D` equal to `V_e`, and give mean defined index zero: an exact
finite null interpretation of the source's approximate-zero random-association statement.
Significance compares observed `V_D` to this permutation distribution, as specified by
`permutationTailProbability`. These are refinements of the partial statistic's specification.
LIAN v3.7 instead uses divisor `M - 1` for `V_D`, leaving `V_e` unchanged; this statement
uses divisor `M`, so the exact permutation mean identities have no sample-variance correction.

Sources: R. Daniels et al., "Genetic surveillance detects both clonal and epidemic
transmission of malaria following enhanced intervention in Senegal", PLoS ONE 8 (2013),
e60780, Methods, https://doi.org/10.1371/journal.pone.0060780; B. Haubold and R. R. Hudson,
"LIAN 3.0: detecting linkage disequilibrium in multilocus data", Bioinformatics 16 (2000),
847–849, https://doi.org/10.1093/bioinformatics/16.9.847. -/
def_wanted standardizedIndexOfAssociation {α : Type*} [DecidableEq α]
    (n l : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ l) :
    {index : (Fin n → Fin l → α) → Option ℝ //
      (∀ (x : Fin n → Fin l → α) (r : ℝ),
        index x = some r ↔ 0 < expectedMismatchVariance x ∧
          r = (mismatchVariance x / expectedMismatchVariance x - 1) / ((l : ℝ) - 1)) ∧
      (∀ x : Fin n → Fin l → α, index x = none ↔ expectedMismatchVariance x = 0) ∧
      (∀ x : Fin n → Fin l → α,
        index x ≠ none ↔ ∃ j : Fin l, 0 < geneDiversity x j ∧ geneDiversity x j < 1) ∧
      (∀ (x : Fin n → Fin l → α) (r : ℝ), index x = some r →
        (0 < r ↔ 0 < ∑ j : Fin l, ∑ k : Fin l with k ≠ j, mismatchCovariance x j k)) ∧
      (∀ x : Fin n → Fin l → α, 0 < expectedMismatchVariance x →
        (∀ j k : Fin l, j ≠ k → mismatchCovariance x j k = 0) → index x = some 0) ∧
      (∀ x : Fin n → Fin l → α,
        (∀ (σ : Fin l → Equiv.Perm (Fin n)) (j : Fin l),
          geneDiversity (permuteAlleles x σ) j = geneDiversity x j) ∧
        (∀ σ : Fin l → Equiv.Perm (Fin n),
          expectedMismatchVariance (permuteAlleles x σ) = expectedMismatchVariance x) ∧
        sampleMean (fun σ : Fin l → Equiv.Perm (Fin n) ↦
          mismatchVariance (permuteAlleles x σ)) = expectedMismatchVariance x ∧
        (0 < expectedMismatchVariance x →
          sampleMean (fun σ : Fin l → Equiv.Perm (Fin n) ↦
            (index (permuteAlleles x σ)).getD 0) = 0))}

end WantedExt.Biology.IndexOfAssociationWanted
