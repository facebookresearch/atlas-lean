/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperRegionL

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- One position of `L` for each value: `[2, 2, 4]` has value zero, `[2, 2, 5]` one, `[2, 3, 6]` two,
-- `[3, 5, 9]` three, `[3, 4, 7]` four and `[3, 4, 8]` five.
example : Equiv (princessRosesHelper (2, 2, 4)) (nimHeap 0) ∧
    Equiv (princessRosesHelper (2, 2, 5)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (2, 3, 6)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (3, 5, 9)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (3, 4, 7)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (3, 4, 8)) (nimHeap 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_iff_of_mem_L _ _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- A position of `L` has no value other than the one Theorem 13 gives: `[3, 4, 7]` has value four,
-- so it has neither value five nor value six.
example : ¬ Equiv (princessRosesHelper (3, 4, 7)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (3, 4, 7)) (nimHeap 6) := by
  refine ⟨?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_iff_of_mem_L _ _ _ _ (by decide) (by decide)
      (by decide)] <;>
    decide
