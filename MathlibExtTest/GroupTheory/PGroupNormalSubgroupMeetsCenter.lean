/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PGroupNormalSubgroupMeetsCenter
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for normal subgroups of a finite `p`-group meeting the center

In the dihedral group of order `8`, every nontrivial normal subgroup meets the center
nontrivially; in particular the center itself is nontrivial.
-/

namespace MathlibExtTest.GroupTheory.PGroupNormalSubgroupMeetsCenter

open MetaMathlibExt

example (N : Subgroup (DihedralGroup 4)) [N.Normal] (hN : N ≠ ⊥) :
    N ⊓ Subgroup.center (DihedralGroup 4) ≠ ⊥ :=
  normal_inf_center_ne_bot_of_card_eq_prime_pow 2 3 (by rw [DihedralGroup.nat_card]; norm_num)
    (by norm_num) N hN

example : Subgroup.center (DihedralGroup 4) ≠ ⊥ := by
  have h := normal_inf_center_ne_bot_of_card_eq_prime_pow 2 3 (by rw [DihedralGroup.nat_card]; norm_num)
    (by norm_num) (⊤ : Subgroup (DihedralGroup 4)) top_ne_bot
  simpa using h

end MathlibExtTest.GroupTheory.PGroupNormalSubgroupMeetsCenter
