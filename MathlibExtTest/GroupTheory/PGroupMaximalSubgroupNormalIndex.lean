/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PGroupMaximalSubgroupNormalIndex
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for maximal subgroups of a finite `p`-group

In the dihedral group of order `8` every maximal subgroup is normal of index `2`.
-/

namespace MathlibExtTest.GroupTheory.PGroupMaximalSubgroupNormalIndex

open MetaMathlibExt

example (M : Subgroup (DihedralGroup 4)) (hM : IsCoatom M) : M.Normal ∧ M.index = 2 :=
  normal_and_index_eq_of_isCoatom_of_card_eq_prime_pow 2 3
    (by rw [DihedralGroup.nat_card]; norm_num) M hM

end MathlibExtTest.GroupTheory.PGroupMaximalSubgroupNormalIndex
