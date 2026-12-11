/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.VotingRules

public section

namespace MathlibExt.GameTheory.SocialChoice

open ArrowWanted Finset

/-- **Borda independence with preference strengths.** Take two profiles of strict rankings of
the same finite candidates by the same finite electorate. If every voter places $a$ the same
signed number of ranks above $b$ in both profiles, the Borda score comparison of $a$ with $b$
is unchanged, including a tie. Scores count the number of candidates below each candidate on
each ballot; adding one point per voter to every score leaves the comparison unchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §13.5(4), p. 220, defines signed preference strengths, and
§13.6, p. 222, states the property for Borda scores with ranks worth $m$ through $1$. The
zero-based scoring convention and exact preservation of score comparisons, including equality
before any tie-break, are justified here. -/
theorem borda_comparison_of_rank_gaps_eq {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    (P Q : Profile A I) (a b : A)
    (h : ∀ i, (rankAbove (P i) b : ℤ) - rankAbove (P i) a =
      (rankAbove (Q i) b : ℤ) - rankAbove (Q i) a) :
    (bordaScore P a ≤ bordaScore P b ↔ bordaScore Q a ≤ bordaScore Q b) ∧
      (bordaScore P a = bordaScore P b ↔ bordaScore Q a = bordaScore Q b) := by
  classical
  have hgap (R : Profile A I) : (bordaScore R a : ℤ) - bordaScore R b =
      ∑ i, ((rankAbove (R i) b : ℤ) - rankAbove (R i) a) := by
    rw [← scoringScore_bordaVector R a, ← scoringScore_bordaVector R b, scoringScore,
      scoringScore, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    omega
  have he : (bordaScore P a : ℤ) - bordaScore P b = (bordaScore Q a : ℤ) - bordaScore Q b := by
    rw [hgap, hgap]; exact sum_congr rfl fun i _ ↦ h i
  omega

end MathlibExt.GameTheory.SocialChoice
