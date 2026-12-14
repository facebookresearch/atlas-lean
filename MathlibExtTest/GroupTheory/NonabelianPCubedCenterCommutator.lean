/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NonabelianPCubedCenterCommutator
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for nonabelian groups of order `p ^ 3`

The dihedral group of order `8` is nonabelian, so its center has order `2` and equals its
commutator subgroup.
-/

namespace MathlibExtTest.GroupTheory.NonabelianPCubedCenterCommutator

open MetaMathlibExt DihedralGroup

private theorem card_dihedral : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
  rw [DihedralGroup.nat_card]; norm_num

private theorem not_comm : ∃ a b : DihedralGroup 4, a * b ≠ b * a :=
  ⟨r 1, sr 0, by decide⟩

example : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 :=
  (card_center_and_quotient_mulEquiv_and_commutator_eq_center 2 card_dihedral not_comm).1

example : commutator (DihedralGroup 4) = Subgroup.center (DihedralGroup 4) :=
  (card_center_and_quotient_mulEquiv_and_commutator_eq_center 2 card_dihedral not_comm).2.2

end MathlibExtTest.GroupTheory.NonabelianPCubedCenterCommutator
