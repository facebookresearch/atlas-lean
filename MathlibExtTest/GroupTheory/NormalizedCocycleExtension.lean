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

import MathlibExt.GroupTheory.NormalizedCocycleExtension
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.PUnit

/-! A nontrivial normalized cocycle on C₂ gives an element of order four in its extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace MathlibExtTest.GroupTheory.NormalizedCocycleExtension
open _root_.NormalizedCocycleExtension

private abbrev G := Multiplicative (ZMod 2)
private abbrev A := Multiplicative (ZMod 2)

private def c : NormalizedCocycle G A where
  cocycle g h := if g = 1 ∨ h = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  one_left := by decide
  one_right := by decide
  cocycle_assoc := by decide

private def x : Extension c := ⟨Multiplicative.ofAdd (1 : ZMod 2), 1⟩

example : Group (Extension c) := inferInstance
example : (extension c).IsCentral := isCentral c
example : (x * x).base = 1 := by decide
example : (x * x).coeff = Multiplicative.ofAdd (1 : ZMod 2) := by decide
example : x * x ≠ 1 := by decide
example : x * x * x * x = 1 := by decide
example : x⁻¹ * x = 1 := by decide
example : (x * x) * x = x * (x * x) := mul_assoc _ _ _

private def twist : CompatibleMap c c where
  f := MonoidHom.id G
  g := MonoidHom.id A
  q g := g
  q_one := rfl
  compat x y := mul_comm _ _

private theorem twistOverBase : (projHom c).comp twist.toHom = projHom c := by
  calc
    (projHom c).comp twist.toHom = twist.f.comp (projHom c) := CompatibleMap.comp_proj twist
    _ = projHom c := MonoidHom.id_comp _

example : twist.toHom x = x⁻¹ := by decide
example : twist.toHom x ≠ x := by decide
example : (CompatibleMap.id c).toHom x = x := by decide

example : (twist.toHom.comp twist.toHom) x = x := by
  rw [← CompatibleMap.toHom_comp]
  decide

example : twist.toHom (inlHom c (Multiplicative.ofAdd (1 : ZMod 2))) =
    inlHom c (Multiplicative.ofAdd (1 : ZMod 2)) :=
  CompatibleMap.toHom_inl twist _

private def d : NormalizedCocycle G PUnit.{1} where
  cocycle _ _ := 1
  one_left _ := rfl
  one_right _ := rfl
  cocycle_assoc _ _ _ := rfl

private def baseQuotient : CompatibleMap c d where
  f := MonoidHom.id G
  g := 1
  q _ := 1
  q_one := rfl
  compat _ _ := Subsingleton.elim _ _

example : baseQuotient.toHom x ≠ 1 := by decide
example : baseQuotient.toHom x * baseQuotient.toHom x = 1 := by decide
example : baseQuotient.toHom (x * x) = 1 := by decide

example : ¬ (extension c).IsUniversal := by
  intro h
  change GroupExtension.IsUniversalFor.{0, 0, 0, 0, 0} (extension c) at h
  obtain ⟨f, _, unique⟩ := h.2 (extension c) (isCentral c)
  have hi : MonoidHom.id (Extension c) = f := unique _ (by ext y; rfl)
  have ht : twist.toHom = f := unique _ twistOverBase
  have hx : twist.toHom x = x := DFunLike.congr_fun (ht.trans hi.symm) x
  exact (by decide : twist.toHom x ≠ x) hx

end MathlibExtTest.GroupTheory.NormalizedCocycleExtension
