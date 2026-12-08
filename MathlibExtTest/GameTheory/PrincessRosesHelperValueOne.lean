/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperValueOne

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- One position from each case on `U ∪ R`: `[1, 1, 1]`; `[x, x, x]` with `x ≡ 3 (mod 4)`;
-- `[x, x, x + 1]` with `x ≡ 1 (mod 4)` and `x ≠ 1`; `[x, x + 1, x + 1]` with `x ≡ 0 (mod 4)` and
-- `x ≠ 0`; and `y + z - x ≡ 1 (mod 4)` with `z > x + 1`.
example : Equiv (princessRosesHelper (1, 1, 1)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (3, 3, 3)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (5, 5, 6)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (4, 5, 5)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (2, 3, 4)) (nimHeap 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add _ _ _ (by decide) (by decide)
      (by decide)).2 (by decide)

-- `[5, 5, 5]` has `y + z - x ≡ 1 (mod 4)` but `z = x`, and `5 ≢ 3 (mod 4)`: it does not have
-- value one.
example : ¬ Equiv (princessRosesHelper (5, 5, 5)) (nimHeap 1) := by
  rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add 5 5 5 (by decide) (by decide)
    (by decide)]
  decide

-- `[2, 2, 3]` and `[6, 6, 7]` have the form `[x, x, x + 1]` with `x ≡ 2 (mod 4)`: they do not have
-- value one.
example : ¬ Equiv (princessRosesHelper (2, 2, 3)) (nimHeap 1) ∧
    ¬ Equiv (princessRosesHelper (6, 6, 7)) (nimHeap 1) := by
  refine ⟨?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add _ _ _ (by decide) (by decide)
      (by decide)] <;>
    decide

-- On `L ∪ D`, `[0, 0, 1]` and `[2, 4, 7]` have parity `[E, E, O]` and value one, while `[1, 1, 2]`
-- (parity `[O, O, E]`) and `[2, 2, 4]` (all even, with `z = x + y`) do not have value one.
example : Equiv (princessRosesHelper (0, 0, 1)) (nimHeap 1) ∧
    Equiv (princessRosesHelper (2, 4, 7)) (nimHeap 1) ∧
    ¬ Equiv (princessRosesHelper (1, 1, 2)) (nimHeap 1) ∧
    ¬ Equiv (princessRosesHelper (2, 2, 4)) (nimHeap 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (princessRosesHelper_equiv_nimHeap_one_iff_of_add_le 0 0 1 (by decide) (by decide)
      (by decide)).2 (by decide)
  · exact (princessRosesHelper_equiv_nimHeap_one_iff_of_add_le 2 4 7 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le 1 1 2 (by decide) (by decide)
      (by decide)]
    decide
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le 2 2 4 (by decide) (by decide)
      (by decide)]
    decide
