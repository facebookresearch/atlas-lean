/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PGroupNormalSubgroupOfEachOrder
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for normal subgroups of every order in a group of prime power order

The dihedral group of order `8` has normal subgroups of orders `1`, `2`, `4` and `8`.
-/

namespace MathlibExtTest.GroupTheory.PGroupNormalSubgroupOfEachOrder

open MetaMathlibExt

private theorem card_dihedral_four : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
  rw [DihedralGroup.nat_card]
  norm_num

example : ∃ H : Subgroup (DihedralGroup 4), H.Normal ∧ Nat.card H = 2 :=
  exists_normal_subgroup_card_eq_prime_pow 2 3 card_dihedral_four 1 (by norm_num)

example : ∃ H : Subgroup (DihedralGroup 4), H.Normal ∧ Nat.card H = 4 :=
  exists_normal_subgroup_card_eq_prime_pow 2 3 card_dihedral_four 2 (by norm_num)

example : ∃ H : Subgroup (DihedralGroup 4), H.Normal ∧ Nat.card H = 1 :=
  exists_normal_subgroup_card_eq_prime_pow 2 3 card_dihedral_four 0 (by norm_num)

end MathlibExtTest.GroupTheory.PGroupNormalSubgroupOfEachOrder
