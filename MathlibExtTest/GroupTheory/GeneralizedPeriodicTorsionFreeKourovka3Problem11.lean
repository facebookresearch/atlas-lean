/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for Kourovka Notebook Problem 3.11

Compute the translations from squaring the two generators and their product, and check the
nonempty product of eight conjugates for the mixed word. The generators are given directly in
Mathlib's infinite dihedral groups.
-/

namespace MathlibExtTest.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11

open DihedralGroup
open MathlibExt.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11Wanted

private abbrev Triple := DihedralGroup 0 × DihedralGroup 0 × DihedralGroup 0
private def a : Triple := (r 1, sr 1, sr 0)
private def b : Triple := (sr 0, r 1, sr 1)

example : a ^ 2 = (r 2, 1, 1) := by decide
example : b ^ 2 = (1, r 2, 1) := by decide
example : (a * b) ^ 2 = (1, 1, r 2) := by decide

example : ¬ IsOfFinOrder a := by
  intro h
  have h₁ := (MonoidHom.fst (DihedralGroup 0) (DihedralGroup 0 × DihedralGroup 0)).isOfFinOrder h
  change IsOfFinOrder (r (1 : ZMod 0)) at h₁
  exact h₁.orderOf_pos.ne' orderOf_r_one

example : Nontrivial (Subgroup.closure ({a, b} : Set Triple)) ∧
    Group.FG (Subgroup.closure ({a, b} : Set Triple)) := by
  refine ⟨⟨⟨⟨a, Subgroup.subset_closure (by simp)⟩, 1, ?_⟩⟩,
    (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr ⟨{a, b}, rfl, by simp⟩)⟩
  intro h
  exact (by decide : a ≠ 1) (congrArg Subtype.val h)

example :
    let x : Fin 8 → Triple := ![1, 1, a, a, b, b, a * b, a * b]
    ((List.finRange 8).map fun i => (x i)⁻¹ * (a * b) * x i).prod = 1 := by decide

example : existsFGTorsionFreeGeneralizedPeriodic :=
  existsFGTorsionFreeGeneralizedPeriodic_holds

end MathlibExtTest.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11
