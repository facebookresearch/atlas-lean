/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperValueSixSeven

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- On `U`, `[9, 11, 14]` and `[17, 19, 22]` have value six; `[10, 12, 15]` (with `x ≡ 2 (mod 8)`),
-- `[9, 10, 14]` and `[9, 11, 15]` do not; and `[9, 11, 14]` does not have value seven.
example : Equiv (princessRosesHelper (9, 11, 14)) (nimHeap 6) ∧
    Equiv (princessRosesHelper (17, 19, 22)) (nimHeap 6) ∧
    ¬ Equiv (princessRosesHelper (10, 12, 15)) (nimHeap 6) ∧
    ¬ Equiv (princessRosesHelper (9, 10, 14)) (nimHeap 6) ∧
    ¬ Equiv (princessRosesHelper (9, 11, 15)) (nimHeap 6) ∧
    ¬ Equiv (princessRosesHelper (9, 11, 14)) (nimHeap 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U 9 11 14 (by decide) (by decide)
      (by decide)).1).2 (by decide)
  · exact ((princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U 17 19 22 (by decide) (by decide)
      (by decide)).1).2 (by decide)
  · rw [(princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U 10 12 15 (by decide) (by decide)
      (by decide)).1]
    decide
  · rw [(princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U 9 10 14 (by decide) (by decide)
      (by decide)).1]
    decide
  · rw [(princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U 9 11 15 (by decide) (by decide)
      (by decide)).1]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U 9 11 14 (by decide) (by decide)
      (by decide)).2

-- On `D`, `[1, 3, 4]` and `[3, 7, 10]` (parity `[O, O, E]`) have value six and not seven, and
-- `[1, 3, 5]` and `[3, 7, 11]` (parity `[O, O, O]`) have value seven and not six.
example : Equiv (princessRosesHelper (1, 3, 4)) (nimHeap 6) ∧
    Equiv (princessRosesHelper (3, 7, 10)) (nimHeap 6) ∧
    ¬ Equiv (princessRosesHelper (1, 3, 4)) (nimHeap 7) ∧
    Equiv (princessRosesHelper (1, 3, 5)) (nimHeap 7) ∧
    Equiv (princessRosesHelper (3, 7, 11)) (nimHeap 7) ∧
    ¬ Equiv (princessRosesHelper (1, 3, 5)) (nimHeap 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (princessRosesHelper_equiv_nimHeap_six_iff_of_mem_D 1 3 4 (by decide) (by decide)
      (by decide)).2 (by decide)
  · exact (princessRosesHelper_equiv_nimHeap_six_iff_of_mem_D 3 7 10 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_seven_iff_of_mem_D 1 3 4 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_seven_iff_of_mem_D 1 3 5 (by decide) (by decide)
      (by decide)).2 (by decide)
  · exact (princessRosesHelper_equiv_nimHeap_seven_iff_of_mem_D 3 7 11 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_six_iff_of_mem_D 1 3 5 (by decide) (by decide)
      (by decide)]
    decide
