/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupGrowthFreeQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Tests for the free-group bound on growth -/

open Group.Generators

private def cyclicTwoGenerators : Group.Generators (Multiplicative (ZMod 2)) Unit where
  val := fun _ => Multiplicative.ofAdd 1
  closure_eq_top := (Subgroup.eq_top_iff' _).mpr fun x => by
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h x.toAdd with hx | hx
    · have he : x = 1 := congrArg Multiplicative.ofAdd hx
      rw [he]
      exact one_mem _
    · have he : x = Multiplicative.ofAdd 1 := congrArg Multiplicative.ofAdd hx
      rw [he]
      exact Subgroup.subset_closure ⟨(), rfl⟩

private def freeOneGenerator : Group.Generators (FreeGroup Unit) Unit :=
  ofFreeGroupHom (MonoidHom.id _) Function.surjective_id

-- The radius-zero ball consists only of the identity, on both sides.
example : cyclicTwoGenerators.growth 0 = 1 ∧ freeOneGenerator.growth 0 = 1 :=
  ⟨cyclicTwoGenerators.growth_zero, freeOneGenerator.growth_zero⟩

-- In the quotient the two signed generators coincide.
example : cyclicTwoGenerators.wordProd [((), true)] =
    cyclicTwoGenerators.wordProd [((), false)] := by
  simp only [wordProd_singleton, Bool.cond_true, Bool.cond_false]
  decide

-- The corresponding free words are still distinct in the radius-one ball.
example : freeOneGenerator.wordLength (FreeGroup.mk [((), true)]) ≤ 1 ∧
    freeOneGenerator.wordLength (FreeGroup.mk [((), false)]) ≤ 1 ∧
    FreeGroup.mk [((), true)] ≠ FreeGroup.mk [((), false)] := by
  refine ⟨?_, ?_, ?_⟩
  · exact (freeOneGenerator.wordLength_le_iff _).mpr ⟨[((), true)], le_rfl, by
      simp [freeOneGenerator, wordProd]⟩
  · exact (freeOneGenerator.wordLength_le_iff _).mpr ⟨[((), false)], le_rfl, by
      simp [freeOneGenerator, wordProd]⟩
  · intro h
    simpa [FreeGroup.toWord_mk, FreeGroup.reduce_singleton] using congrArg FreeGroup.toWord h

-- With no generators the free group is trivial, so even positive-radius balls have size one.
example (r : ℕ) :
    (ofFreeGroupHom (MonoidHom.id (FreeGroup Empty)) Function.surjective_id).growth r = 1 := by
  let P := ofFreeGroupHom (MonoidHom.id (FreeGroup Empty)) Function.surjective_id
  have hlo := P.growth_pos r
  have hhi := P.growth_le_card r
  have hcard : Nat.card (FreeGroup Empty) = 1 := Nat.card_unique
  rw [hcard] at hhi
  exact Nat.le_antisymm hhi hlo

-- The public bound gives both the same-radius comparison and the explicit base-three bound.
example (r : ℕ) : cyclicTwoGenerators.growth r ≤ freeOneGenerator.growth r ∧
    freeOneGenerator.growth r ≤ 3 ^ r := by
  simpa [freeOneGenerator] using cyclicTwoGenerators.growth_le_freeGroup_growth r
