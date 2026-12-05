/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NilpotentIteratedCommutator
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Boundary cases and the order of nesting of iterated commutators. -/

open MathlibExt.GroupTheory Subgroup DihedralGroup
open scoped commutatorElement

-- The empty list returns the initial element, which need not be the identity.
example : ([] : List (DihedralGroup 4)).foldl (fun a b ↦ ⁅a, b⁆) (r 1) = r 1 ∧
    (r 1 : DihedralGroup 4) ≠ 1 := ⟨rfl, by decide⟩

-- At length one the condition is ordinary commutativity.
example {G : Type*} [Group G] (x y : G) :
    [y].foldl (fun a b ↦ ⁅a, b⁆) x = 1 ↔ x * y = y * x :=
  commutatorElement_eq_one_iff_mul_comm

-- The dihedral group of order eight is not abelian, but all its triple commutators vanish.
example : [(sr 0 : DihedralGroup 4)].foldl (fun a b ↦ ⁅a, b⁆) (r 1) = r 2 ∧
    (r 2 : DihedralGroup 4) ≠ 1 := by decide

private theorem dihedralFour_triple_commutator :
    ∀ x y z : DihedralGroup 4, ⁅⁅x, y⁆, z⁆ = 1 := by decide

-- In the dihedral group of order six, left and right nesting can give different answers.
example :
    let s : DihedralGroup 3 := sr 0
    let t : DihedralGroup 3 := r 1
    [s, t].foldl (fun a b ↦ ⁅a, b⁆) s = 1 ∧ ⁅s, ⁅s, t⁆⁆ ≠ 1 := by decide

example : upperCentralSeries (DihedralGroup 4) 2 = ⊤ := by
  apply (upperCentralSeries_eq_top_iff_left_normed_commutator_eq_one 2).mpr
  intro x l hl
  obtain ⟨y, z, rfl⟩ := List.length_eq_two.mp hl
  exact dihedralFour_triple_commutator x y z

example : upperCentralSeries (DihedralGroup 4) 1 ≠ ⊤ := by
  intro h
  have heq := (upperCentralSeries_eq_top_iff_left_normed_commutator_eq_one 1).mp h
    (r 1) [sr 0] rfl
  exact (by decide : ⁅(r 1 : DihedralGroup 4), (sr 0 : DihedralGroup 4)⁆ ≠ 1) heq
