/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperRegionR

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- One position of `R` for each value: `[2, 6, 6]` has value zero, `[1, 5, 5]` one, `[2, 7, 7]` two,
-- `[1, 4, 4]` three, `[3, 9, 10]` four and `[3, 8, 9]` five.
example : Equiv (princessRosesHelper (2, 6, 6)) (nimHeap 0) ∧
    Equiv (princessRosesHelper (1, 5, 5)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (2, 7, 7)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (1, 4, 4)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (3, 9, 10)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (3, 8, 9)) (nimHeap 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_iff_of_mem_R _ _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- A position of `R` has no value other than the one Theorem 13 gives: `[3, 9, 10]` has value four,
-- so it has neither value five nor value six.
example : ¬ Equiv (princessRosesHelper (3, 9, 10)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (3, 9, 10)) (nimHeap 6) := by
  refine ⟨?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_iff_of_mem_R _ _ _ _ (by decide) (by decide)
      (by decide)] <;>
    decide
