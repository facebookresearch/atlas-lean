/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SylverCoinageFourOddEven
import MathlibExt.Combinatorics.SylverCoinageLegalMoves

namespace MetaMathlibExt

-- With the smallest even reply, 3 is a winning move: after it, only 1 is legal.
example : IsSylverNPosition {4, 5, 2} := by
  refine .move (q := 3) ?_ (.intro (by simp) ?_)
  · rw [Set.insert_comm 4 5, SylverCoinage.mem_sylverLegalMoves_insert_iff]
    intro k m hm heq
    obtain ⟨i, j, rfl⟩ := (AddSubmonoid.mem_closure_pair 4 2 m).mp hm
    simp only [smul_eq_mul] at heq
    omega
  · intro q hq
    have hq0 : q ≠ 0 := fun h => zero_notMem_sylverLegalMoves _ (h ▸ hq)
    have hq1 : q = 1 := by
      by_contra hne
      rw [show insert 3 ({4, 5, 2} : Set ℕ) = insert 2 ({3, 4, 5} : Set ℕ) by
          ext n
          simp [or_left_comm, or_comm], SylverCoinage.mem_sylverLegalMoves_insert_iff] at hq
      by_cases heven : q % 2 = 0
      · exact hq (q / 2) 0 (zero_mem _) (by omega)
      · exact hq ((q - 3) / 2) 3 (AddSubmonoid.subset_closure (by simp)) (by omega)
    subst q
    exact .one_mem (Set.mem_insert _ _)

-- Example 5 in the source: 10 is a legal even reply to 4 and 7.
example : IsSylverNPosition {4, 7, 10} := by
  refine isSylverNPosition_four_odd_even (by decide) ⟨3, rfl⟩ ⟨5, rfl⟩ ?_
  rw [SylverCoinage.mem_sylverLegalMoves_insert_iff]
  intro k m hm heq
  obtain ⟨j, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hm
  simp only [smul_eq_mul] at heq
  omega

end MetaMathlibExt
