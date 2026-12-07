/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SPerfect

/-!
# Tests for unions and intersections of weight sets
-/

namespace MetaMathlibExt

private def weights (b : Bool) : Set ℤ := if b then {-1, 1} else {1}

-- The union of the two different weight sets is {-1, 1}; twelve belongs on both sides.
example : (12 : ℤ) ∈ (⋃ b, {n : ℤ | IsSPerfect (weights b) n}) ∧
    IsSPerfect (⋃ b, weights b) 12 := by
  constructor
  · exact Set.mem_iUnion.mpr ⟨true, isSPerfect_neg_one_one_twelve⟩
  · have h : (⋃ b, weights b) = ({-1, 1} : Set ℤ) := by
      ext a
      constructor
      · intro ha
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ha
        cases b with
        | false => exact Set.mem_insert_of_mem _ (by simpa [weights] using hb)
        | true => simpa [weights] using hb
      · exact fun ha => Set.mem_iUnion.mpr ⟨true, ha⟩
    rw [h]
    exact isSPerfect_neg_one_one_twelve

-- Six belongs on both sides for the intersection of two copies of {1}.
example : IsSPerfect (⋂ _ : Bool, ({1} : Set ℤ)) 6 ∧
    (6 : ℤ) ∈ ⋂ _ : Bool, {n : ℤ | IsSPerfect {1} n} := by
  constructor
  · simpa only [Set.iInter_const] using isSPerfect_one_six
  · exact Set.mem_iInter.mpr fun _ => isSPerfect_one_six

-- A client can use the inclusion for a nonconstant family.
example : IsSPerfect (⋃ b, weights b) 12 :=
  (iUnion_setOf_isSPerfect_subset_and_setOf_isSPerfect_iInter_subset weights).1
    (Set.mem_iUnion.mpr ⟨true, isSPerfect_neg_one_one_twelve⟩)

end MetaMathlibExt
