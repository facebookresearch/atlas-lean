/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperValueTwo

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- One position from each case (a)–(h) on `U`: `[5, 5, 5]`, `[3, 3, 4]`, `[6, 7, 7]`, `[5, 5, 7]`,
-- `[4, 5, 6]`, `[3, 5, 5]`, then `[9, 9, 15]`, `[8, 9, 14]` and `[2, 4, 5]` for the three
-- alternatives of (g), and `[7, 7, 12]` for (h).
example : Equiv (princessRosesHelper (5, 5, 5)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (3, 3, 4)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (6, 7, 7)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (5, 5, 7)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (4, 5, 6)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (3, 5, 5)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (9, 9, 15)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (8, 9, 14)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (2, 4, 5)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (7, 7, 12)) (nimHeap 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- Case (i) on `U`, with `y + z - x ≡ 2` (`[3, 6, 7]`) and `≡ 6 (mod 8)` (`[4, 9, 9]`).
example : Equiv (princessRosesHelper (3, 6, 7)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (4, 9, 9)) (nimHeap 2) := by
  refine ⟨?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- Positions of `U` without value two: `[1, 1, 1]` and `[2, 3, 3]` are the members `x = 1` of (a)
-- and `x = 2` of (c) that those cases exclude, `[2, 2, 3]` has `x ≡ 2 (mod 4)` in the shape of (b),
-- and `[7, 8, 13]` is excluded from (i) as `y + z - x ≡ 6 (mod 8)`, `z > x + 4` and `y ≤ x + 1`.
example : ¬ Equiv (princessRosesHelper (1, 1, 1)) (nimHeap 2) ∧
    ¬ Equiv (princessRosesHelper (2, 3, 3)) (nimHeap 2) ∧
    ¬ Equiv (princessRosesHelper (2, 2, 3)) (nimHeap 2) ∧
    ¬ Equiv (princessRosesHelper (7, 8, 13)) (nimHeap 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)] <;>
    decide

-- On `R` and `D` the value-two pattern is `[E, O, O]`, on `L` it is `y + 2z - 2x ≡ 3 (mod 4)`.
example : Equiv (princessRosesHelper (2, 7, 7)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (2, 3, 6)) (nimHeap 2) ∧
    ¬ Equiv (princessRosesHelper (3, 5, 9)) (nimHeap 2) ∧
    Equiv (princessRosesHelper (0, 1, 1)) (nimHeap 2) ∧
    ¬ Equiv (princessRosesHelper (1, 3, 4)) (nimHeap 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R 2 7 7 (by decide) (by decide)
      (by decide)).2 (by decide)
  · exact (princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L 2 3 6 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L 3 5 9 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D 0 1 1 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D 1 3 4 (by decide) (by decide)
      (by decide)]
    decide
