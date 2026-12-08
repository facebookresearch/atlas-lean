/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperRegionD

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- One position of `D` for each value, one for each parity pattern: `[0, 2, 2]` has value zero,
-- `[0, 2, 3]` one, `[0, 1, 1]` two, `[0, 1, 2]` three, `[1, 4, 5]` four, `[1, 4, 6]` five,
-- `[1, 3, 4]` six and `[1, 3, 5]` seven.
example : Equiv (princessRosesHelper (0, 2, 2)) (nimHeap 0) ∧
    Equiv (princessRosesHelper (0, 2, 3)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (0, 1, 1)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (0, 1, 2)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (1, 4, 5)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (1, 4, 6)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (1, 3, 4)) (nimHeap 6) ∧
    Equiv (princessRosesHelper (1, 3, 5)) (nimHeap 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_iff_of_mem_D _ _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- A position of `D` has no value other than the one Theorem 13 gives: `[1, 3, 5]` has value
-- seven, so it has neither value six nor value eight.
example : ¬ Equiv (princessRosesHelper (1, 3, 5)) (nimHeap 6) ∧
    ¬ Equiv (princessRosesHelper (1, 3, 5)) (nimHeap 8) := by
  refine ⟨?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_iff_of_mem_D _ _ _ _ (by decide) (by decide)
      (by decide)] <;>
    decide
