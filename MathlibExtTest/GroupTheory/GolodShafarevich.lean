/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GolodShafarevich

namespace MathlibExt.GroupTheory.GolodShafarevichWanted.GroupTheory.GolodShafarevichTest

open MathlibExt.GroupTheory.GolodShafarevich MonoidAlgebra

#check @golod_shafarevich_inequality
#check @finrank_relKer_le_finrank_relKerGen_add_finrank_H2
#check @card_mul_add_le
#check @relKer_le_augPowPi_one
#check @exists_ne_one_le_ker_of_ne_top
#check @sq_lt_four_mul_of_recurrence

/-- Each `g - 1` lies in the augmentation ideal, and `1` does not. -/
example {k G : Type*} [Field k] [Group G] (g : G) :
    of k G g - 1 ∈ augIdeal k G ∧ (1 : MonoidAlgebra k G) ∉ augIdeal k G :=
  ⟨of_sub_one_mem_augIdeal g, one_notMem_augIdeal⟩

/-- The zeroth term of the augmentation filtration is everything, the first is the
augmentation ideal, and the filtration decreases. -/
example {k G : Type*} [Field k] [Group G] (n : ℕ) :
    augPow k G 0 = ⊤ ∧ augPow k G 1 = augIdeal k G ∧ augPow k G (n + 1) ≤ augPow k G n :=
  ⟨augPow_zero, augPow_one, augPow_succ_le n⟩

/-- The family of all elements of a finite group maps onto the augmentation ideal. -/
example {k G : Type*} [Field k] [Group G] [Fintype G] :
    LinearMap.range (relMap (k := k) (id : G → G)) = augIdeal k G :=
  range_relMap _ (by simp)

/-- The sequence `0, 1, 2, 2, 2, …` satisfies the recurrence with `d = m = 1`, consistent with
`1 ^ 2 < 4 * 1`. -/
example : (1 : ℕ) ^ 2 < 4 * 1 :=
  sq_lt_four_mul_of_recurrence (b := fun n => min n 2) (N := 2) (by simp) (by simp)
    (fun _ => min_le_right _ _) le_rfl (fun n => by omega)

/-- A nontrivial finite `p`-group with the discrete topology has nonzero relation rank:
`H²(Q, 𝔽_p) ≠ 0`. -/
example (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [DiscreteTopology Q] [Finite Q] [Nontrivial Q]
    (hQ : IsPGroup p Q) : 0 < relationRank p Q := by
  have h := golod_shafarevich_inequality p Q hQ inferInstance
  have h0 : (0 : ℝ) ≤ (generatorRank Q : ℝ) ^ 2 := sq_nonneg _
  exact_mod_cast (by linarith : (0 : ℝ) < relationRank p Q)

end MathlibExt.GroupTheory.GolodShafarevichWanted.GroupTheory.GolodShafarevichTest
