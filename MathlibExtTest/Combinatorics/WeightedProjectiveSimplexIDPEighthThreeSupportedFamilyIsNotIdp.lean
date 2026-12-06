/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPEighthThreeSupportedFamilyIsNotIdp

/-!
# Tests for Case (viii) of the three-supported classification

Two positive support families exercise reflexivity and failure of integer decomposition.
A third example shows that the multiplicity equation does not suffice for reflexivity.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 9.
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPEighthThreeSupportedFamilyIsNotIdp

open MetaMathlibExt

private def firstMultiplicity : Fin 3 → ℕ := ![1, 1, 2]
private def secondMultiplicity : Fin 3 → ℕ := ![2, 2, 6]

private theorem first_family :
    IsReflexive (weightedSimplexList [2, 9, 12, 12]) ∧
      ¬HasIDP (weightedSimplexList [2, 9, 12, 12]) := by
  have h := eighth_three_supported_family_is_not_idp firstMultiplicity 1 1
    (by decide) (by decide) (by decide) (by decide)
    (by unfold SatisfiesSupportIDPNecessary; decide)
  exact h

private theorem second_family :
    IsReflexive (weightedSimplexList [3, 3, 49, 49, 105, 105, 105, 105, 105, 105]) ∧
      ¬HasIDP (weightedSimplexList [3, 3, 49, 49, 105, 105, 105, 105, 105, 105]) := by
  have h := eighth_three_supported_family_is_not_idp secondMultiplicity 1 2
    (by decide) (by decide) (by decide) (by decide)
    (by unfold SatisfiesSupportIDPNecessary; decide)
  exact h

example : IsReflexive (weightedSimplexList [2, 9, 12, 12]) := first_family.1

example : ¬HasIDP (weightedSimplexList [2, 9, 12, 12]) := first_family.2

example : IsReflexive
    (weightedSimplexList [3, 3, 49, 49, 105, 105, 105, 105, 105, 105]) := second_family.1

example : ¬HasIDP
    (weightedSimplexList [3, 3, 49, 49, 105, 105, 105, 105, 105, 105]) := second_family.2

example : firstMultiplicity 2 = 1 * 2 * firstMultiplicity 1 + 1 - 2 + 1 := by decide

example : ¬SatisfiesSupportIDPNecessary (threeSupportFamily 7 2 1 firstMultiplicity)
    firstMultiplicity := by
  unfold SatisfiesSupportIDPNecessary
  decide

example : expandSupport (threeSupportFamily 7 2 1 firstMultiplicity) firstMultiplicity =
    [3, 20, 24, 24] := by decide

example : ¬IsReflexive (weightedSimplexList [3, 20, 24, 24]) := by
  intro h
  have hd := (isReflexive_weightedSimplexList_iff [3, 20, 24, 24] (by decide)).mp h 20
    (by decide)
  exact (by decide : ¬(20 : ℕ) ∣ 72) hd

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPEighthThreeSupportedFamilyIsNotIdp
