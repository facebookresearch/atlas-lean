/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperValueThree

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- The six triples of case (a) on `U`.
example : Equiv (princessRosesHelper (1, 2, 2)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (2, 2, 3)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (5, 6, 6)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (6, 6, 7)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (3, 4, 5)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (5, 5, 8)) (nimHeap 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- One position from each of the cases (b)–(g) on `U`: `[8, 8, 9]`, `[11, 12, 12]`,
-- `[9, 10, 11]`, `[9, 9, 16]`, then `[7, 8, 13]` and `[5, 8, 11]` for the two alternatives of (f),
-- and `[5, 6, 10]` and `[4, 9, 10]` for `y + z - x ≡ 3` and `≡ 7 (mod 8)` in (g).
example : Equiv (princessRosesHelper (8, 8, 9)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (11, 12, 12)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (9, 10, 11)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (9, 9, 16)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (7, 8, 13)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (5, 8, 11)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (5, 6, 10)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (4, 9, 10)) (nimHeap 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- Positions of `U` without value three: `[4, 4, 5]`, `[3, 4, 4]` and `[5, 6, 7]` are the members
-- of the families (b)–(d) that those cases exclude, `[8, 9, 14]` is excluded from (g) as
-- `y + z - x ≡ 7 (mod 8)`, `z > x + 4` and `y ≤ x + 2`, and `[5, 8, 12]` as
-- `y + z - x ≡ 7 (mod 8)`, `y ≤ 2x` and `x + y - z ≤ 3`.
example : ¬ Equiv (princessRosesHelper (4, 4, 5)) (nimHeap 3) ∧
    ¬ Equiv (princessRosesHelper (3, 4, 4)) (nimHeap 3) ∧
    ¬ Equiv (princessRosesHelper (5, 6, 7)) (nimHeap 3) ∧
    ¬ Equiv (princessRosesHelper (8, 9, 14)) (nimHeap 3) ∧
    ¬ Equiv (princessRosesHelper (5, 8, 12)) (nimHeap 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)] <;>
    decide

-- On `R` the value-three condition is `y + z - x ≡ 3 (mod 4)`, on `L` it is
-- `y + 2z - 2x ≡ 1 (mod 4)` and on `D` it is the parity pattern `[E, O, E]`.
example : Equiv (princessRosesHelper (1, 4, 4)) (nimHeap 3) ∧
    ¬ Equiv (princessRosesHelper (2, 7, 7)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (3, 5, 9)) (nimHeap 3) ∧
    ¬ Equiv (princessRosesHelper (2, 3, 6)) (nimHeap 3) ∧
    Equiv (princessRosesHelper (0, 1, 2)) (nimHeap 3) ∧
    ¬ Equiv (princessRosesHelper (0, 1, 3)) (nimHeap 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R 1 4 4 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R 2 7 7 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L 3 5 9 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L 2 3 6 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D 0 1 2 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D 0 1 3 (by decide) (by decide)
      (by decide)]
    decide
