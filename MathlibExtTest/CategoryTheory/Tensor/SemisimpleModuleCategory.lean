/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Tensor.SemisimpleModuleCategory

/-! # Tests for finite semisimple module categories -/

set_option autoImplicit false

namespace MathlibExtTest.CategoryTheory.Tensor.SemisimpleModuleCategory

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open MetaMathlibExt MetaMathlibExt.FusionModule
open scoped MonoidalLeftAction

attribute [local instance] prodPreadditive prodLinear prodLeftAction

universe u₁ v₁ u₂ v₂ w

section Products

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

-- Acting and acted-on categories have independent universes.
example (c : C) (x y : M) : c ⊙ₗ (x, y) = (c ⊙ₗ x, c ⊙ₗ y) := rfl

example {F : Type w} [Field F] [Preadditive M] [Linear F M]
    {x y : M × M} (r : F) (f : x ⟶ y) :
    (r • f : x ⟶ y) = (r • f.1, r • f.2) := rfl

end Products

section Regular

variable (F : Type w) [Field F] (C : Type u₁) [Category.{v₁} C] [Fusion F C]

example : IsFiniteSemisimple F C C := isFiniteSemisimple_self F C

-- The reflexive equivalence of the product has all three module-functor fields.
private def productIdentity : ModuleFunctor F C
    (CategoryTheory.Equivalence.refl (C := C × C)).functor where
  additive := inferInstanceAs (𝟭 (C × C)).Additive
  linear := inferInstanceAs ((𝟭 (C × C)).Linear F)
  leftLinear :=
    { μₗ := fun _ _ => 𝟙 _
      δₗ := fun _ _ => 𝟙 _
      μₗ_comp_δₗ := fun _ _ => Category.id_comp _
      δₗ_comp_μₗ := fun _ _ => Category.id_comp _ }

-- Two nonzero copies really do violate the nondecomposition condition.
example : ¬ IsIndecomposable F C (C × C) := by
  intro h
  let _ : Simple (𝟙_ C) := Fusion.simple_monoidal_unit (k := F)
  have hn : ∃ x : C, ¬ IsZero x := ⟨𝟙_ C, Simple.not_isZero _⟩
  exact h.2 ⟨C, C, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    isFiniteSemisimple_self F C, isFiniteSemisimple_self F C, hn, hn,
    CategoryTheory.Equivalence.refl, ⟨productIdentity F C⟩⟩

end Regular
end MathlibExtTest.CategoryTheory.Tensor.SemisimpleModuleCategory
