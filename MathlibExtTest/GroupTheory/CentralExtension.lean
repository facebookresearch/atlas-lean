/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.GroupTheory.CentralExtension
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! Universality at the trivial group and uniqueness of actual lifts from A₅. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MathlibExtTest.GroupTheory.CentralExtension

universe u v

example {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G) :
    S.IsCentral ↔ S.inl.range ≤ Subgroup.center E := by
  rw [GroupExtension.IsCentral, S.range_inl_eq_ker_rightHom]

private def unitExtension : GroupExtension PUnit.{1} PUnit.{1} PUnit.{1} where
  inl := MonoidHom.id _
  rightHom := MonoidHom.id _
  inl_injective := fun _ _ h => h
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · intro _
      change x = 1
      exact Subsingleton.elim _ _
    · intro _
      exact ⟨x, rfl⟩
  rightHom_surjective := fun x => ⟨x, rfl⟩

private theorem unitCentral : unitExtension.IsCentral := by
  intro x _
  exact Subgroup.mem_center_iff.mpr (fun _ => Subsingleton.elim _ _)

private theorem unitUniversalFor :
    GroupExtension.IsUniversalFor.{0, 0, 0, u, v} unitExtension := by
  refine ⟨unitCentral, ?_⟩
  intro N E _ _ S _
  refine ⟨1, ?_, ?_⟩
  · ext x
  · intro f _
    ext x
    calc
      f x = f 1 := congrArg f (Subsingleton.elim _ _)
      _ = 1 := map_one f
      _ = (1 : PUnit.{1} →* E) x := rfl

example : GroupExtension.IsUniversalFor.{0, 0, 0, u, v} unitExtension := unitUniversalFor

example : unitExtension.IsUniversal := unitUniversalFor

private abbrev P := alternatingGroup (Fin 5)
private abbrev Z := Multiplicative (ZMod 2)

private instance : Group.IsPerfect P where
  commutator_eq_top := commutator_alternatingGroup_eq_top (by simp)

private def firstProjection : P × Z →* P := MonoidHom.fst P Z

private def firstLift : P →* P × Z := (MonoidHom.id P).prod (1 : P →* Z)

private theorem projectionKernelCentral : firstProjection.ker ≤ Subgroup.center (P × Z) := by
  intro x hx
  change x.1 = 1 at hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply Prod.ext
  · change y.1 * x.1 = x.1 * y.1
    simp only [hx, mul_one, one_mul]
  · change y.2 * x.2 = x.2 * y.2
    exact mul_comm _ _

private def kernelElement : P × Z := (1, Multiplicative.ofAdd (1 : ZMod 2))

example : kernelElement ∈ firstProjection.ker := rfl

example : kernelElement ≠ 1 := by
  intro h
  have hz : Multiplicative.ofAdd (1 : ZMod 2) = (1 : Z) := congrArg Prod.snd h
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Z)) hz

example (g : P →* P × Z) (hg : firstProjection.comp g = MonoidHom.id P) :
    g = firstLift := by
  apply MonoidHom.eq_of_comp_eq_of_ker_le_center projectionKernelCentral
  calc
    firstProjection.comp g = MonoidHom.id P := hg
    _ = firstProjection.comp firstLift := by ext x; rfl

end MathlibExtTest.GroupTheory.CentralExtension
