/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPExactlyTwoHeightTwo

/-!
# Tests for the two Hilbert basis exceptions

For the interior parameter `n = 3`, the height-two slice has cardinality two, and all slices
above height two are empty.
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPExactlyTwoHeightTwo

open MetaMathlibExt

example : Set.ncard {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | a.1 = 2} = 2 := by
  have h := almostIDP_exactly_two_height_two 3 (by decide)
  have heq : {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | a.1 = 2} =
      {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | 1 < a.1} := by
    ext a
    constructor
    · rintro ⟨ha, hk⟩
      exact ⟨ha, by omega⟩
    · rintro ⟨ha, hk⟩
      exact ⟨ha, h.2 a ha hk⟩
  rw [heq]
  exact h.1

example : {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | 2 < a.1} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  rintro a ⟨ha, hk⟩
  have h := (almostIDP_exactly_two_height_two 3 (by decide)).2 a ha (by omega)
  omega

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPExactlyTwoHeightTwo
