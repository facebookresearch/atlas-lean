/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperValueFive

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- The two triples of the first case on `U`, and one position from each of the other cases:
-- `[12, 13, 15]`, `[11, 13, 14]`, `[10, 11, 15]`, `[9, 10, 15]`, `[7, 9, 13]` and `[5, 9, 11]`.
example : Equiv (princessRosesHelper (3, 4, 4)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (7, 8, 9)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (12, 13, 15)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (11, 13, 14)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (10, 11, 15)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (9, 10, 15)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (7, 9, 13)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (5, 9, 11)) (nimHeap 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_five_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- Positions of `U` without value five: `[4, 5, 7]`, `[8, 9, 11]`, `[3, 5, 6]` and `[7, 9, 10]`
-- are the members of `U` in the families of the second and third cases that those cases exclude,
-- `[9, 11, 14]` has value six, `[6, 8, 13]` has `x + y - z ≤ 2`, and `[4, 9, 10]` has `y > 2x`.
example : ¬ Equiv (princessRosesHelper (4, 5, 7)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (8, 9, 11)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (3, 5, 6)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (7, 9, 10)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (9, 11, 14)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (6, 8, 13)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (4, 9, 10)) (nimHeap 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)] <;>
    decide

-- On `R` the value-five condition is that `x` is odd and `y + z - x ≡ 2 (mod 4)`, and on `L` and
-- on `D` it is the parity pattern `[O, E, E]`.
example : Equiv (princessRosesHelper (3, 8, 9)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (3, 9, 10)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (3, 4, 8)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (3, 4, 7)) (nimHeap 5) ∧
    Equiv (princessRosesHelper (1, 4, 6)) (nimHeap 5) ∧
    ¬ Equiv (princessRosesHelper (1, 4, 5)) (nimHeap 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (princessRosesHelper_equiv_nimHeap_five_iff_of_mem_R 3 8 9 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_R 3 9 10 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_five_iff_of_mem_L 3 4 8 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_L 3 4 7 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_five_iff_of_mem_D 1 4 6 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_D 1 4 5 (by decide) (by decide)
      (by decide)]
    decide
