/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Probability.Statistics.MannWhitneyAUC

/-! # Expected AUC of a finite ranking -/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

variable {n : ℕ}

/-- Area under the empirical ROC curve when the positives are `s` and rank zero is best.
The sample scores are negative ranks, so distinct labels cannot tie. -/
noncomputable def rankedSubsetAUC (r : Fin n ≃ Fin n) (s : Finset (Fin n)) : ℝ :=
  let scores (members : Finset (Fin n)) : Fin (Fintype.card ↥members) → ℝ :=
    fun j => -((r ((Fintype.equivFin ↥members).symm j).val).val : ℝ)
  empiricalAUC (scores s) (scores (Finset.univ \ s))

/-- A probability mass assignment on nonempty proper subsets of the ranked population. -/
def IsProperSubsetLaw (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧ ∀ s, ¬ (0 < s.card ∧ s.card < n) → w s = 0

/-- Average of the empirical AUC over the random positive subset. -/
noncomputable def expectedRankingAUC (w : Finset (Fin n) → ℝ) (r : Fin n ≃ Fin n) : ℝ :=
  ∑ s, w s * rankedSubsetAUC r s

/-- Marginal probability that an item belongs to the random positive subset. -/
noncomputable def rankMembershipProb (w : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ s, if i ∈ s then w s else 0

/-- Marginal membership weighted by the reciprocal number of positive-negative pairs. -/
noncomputable def rankWeightedMembership (w : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ s, if i ∈ s ∧ 0 < s.card ∧ s.card < n then
    w s / ((s.card : ℝ) * ((n : ℝ) - s.card)) else 0

/-- Expected size-dependent constant in the random-size rank-sum formula. -/
noncomputable def rankSizeCorrection (w : Finset (Fin n) → ℝ) : ℝ :=
  ∑ s, if 0 < s.card ∧ s.card < n then
    w s * ((s.card : ℝ) + 1) / (2 * ((n : ℝ) - s.card)) else 0

/-- A ranking lists larger weights first, with arbitrary ordering among equal weights. -/
def RanksByDecreasing (q : Fin n → ℝ) (r : Fin n ≃ Fin n) : Prop :=
  ∀ i j, r i ≤ r j → q j ≤ q i

/-- **Expected AUC of a ranking.** For a fixed positive-set size `m`, the expected
AUC is one minus the excess of the expected one-based rank sum above `m(m+1)/2`,
divided by `m(n-m)`. A ranking by decreasing membership probability is optimal.
For a random size, each membership contribution is weighted by the reciprocal
pair count at that size, and a ranking by decreasing weighted membership is
optimal; the size-dependent constant is averaged over the same law.

Source: Alexeev, Isomurodov, Sukhov, Korotkevich and Sergushichev (2020),
DOI:10.1186/s12859-020-03572-9, Lemma 1 for the fixed-size formula; the random-size
formula is obtained by conditioning on size and averaging that formula. -/
theorem_wanted expectedRankingAUC_rankSum
    (w : Finset (Fin n) → ℝ) (hw : IsProperSubsetLaw w) (r : Fin n ≃ Fin n) :
    (∀ m : ℕ, 0 < m → m < n → (∀ s, s.card ≠ m → w s = 0) →
      expectedRankingAUC w r =
        1 - ((∑ i, ((r i).val + 1 : ℝ) * rankMembershipProb w i) -
          (m : ℝ) * ((m : ℝ) + 1) / 2) / ((m : ℝ) * ((n : ℝ) - m)) ∧
      (RanksByDecreasing (rankMembershipProb w) r →
        ∀ other, expectedRankingAUC w other ≤ expectedRankingAUC w r)) ∧
    (expectedRankingAUC w r =
      1 - (∑ i, ((r i).val + 1 : ℝ) * rankWeightedMembership w i) + rankSizeCorrection w ∧
      (RanksByDecreasing (rankWeightedMembership w) r →
        ∀ other, expectedRankingAUC w other ≤ expectedRankingAUC w r))

end ProbabilityTheory
