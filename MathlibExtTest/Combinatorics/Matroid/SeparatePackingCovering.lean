/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.SeparatePackingCovering

namespace SeparatePackingCoveringTest

open Matroid Matroid.SeparatePackingCovering Set

private def choose (i : Bool) : Matroid Bool := uniqueBaseOn {i} univ

private lemma base_choose (i : Bool) : (choose i).IsBase {i} := by
  rw [choose, uniqueBaseOn_isBase_iff (subset_univ _)]

-- Both elements are covered, even though each matroid contributes only one.
example : FamilyCovering (univ : Set Bool) choose := by
  refine familyCovering_iff.mpr ⟨fun i ↦ {i}, fun i ↦ (base_choose i).indep, ?_⟩
  ext b
  simp

-- The same witnesses span their respective matroids and are pairwise disjoint.
example : FamilyPacking choose := by
  refine familyPacking_iff.mpr ⟨fun i ↦ {i}, ?_, fun i ↦ (base_choose i).spanning⟩
  intro i j hij
  simpa using hij

-- Repeating one of the matroids keeps both independent sets away from `true`.
example : ¬ FamilyCovering (univ : Set Bool) (fun _ : Bool ↦ choose false) := by
  intro hc
  obtain ⟨I, hI, h⟩ := familyCovering_iff.mp hc
  have htrue : true ∈ ⋃ i, I i := by rw [h]; exact mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.mp htrue
  have hsub := hI i
  rw [choose, uniqueBaseOn_indep_iff (subset_univ _)] at hsub
  simpa using hsub hi

end SeparatePackingCoveringTest
