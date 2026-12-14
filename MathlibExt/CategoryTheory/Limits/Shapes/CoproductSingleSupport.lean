/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Coproducts supported at one actual index

A family with zero objects away from one chosen index has its coproduct,
even when the category has no general coproduct-shape instance. The actual
cofan is the retained object, with its identity injection and zero maps
from the other objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} (F : I → C)

/-- Retain the actual object at one index as the point of the canonical cofan. -/
def singleSupportCofan (i₀ : I) : Cofan F := by
  classical
  exact Cofan.mk (F i₀) (fun i =>
    if h : i = i₀ then eqToHom (congrArg F h) else 0)

@[simp]
theorem singleSupportCofan_inj_self (i₀ : I) :
    (singleSupportCofan F i₀).inj i₀ = 𝟙 (F i₀) := by
  classical
  simp only [singleSupportCofan, cofan_mk_inj, dif_pos rfl, eqToHom_refl]

/-- Zero objects at every other index earn the actual coproduct universal property. -/
def singleSupportCofanIsColimit (i₀ : I) (hF : ∀ i, i ≠ i₀ → IsZero (F i)) :
    IsColimit (singleSupportCofan F i₀) := by
  classical
  refine Cofan.IsColimit.mk _ (fun s => s.inj i₀) ?_ ?_
  · intro s i
    by_cases hi : i = i₀
    · subst i
      simp only [singleSupportCofan_inj_self, Category.id_comp]
    · exact (hF i hi).eq_of_src _ _
  · intro s m hm
    simpa only [singleSupportCofan_inj_self, Category.id_comp] using hm i₀

/-- A family supported at one actual index has its coproduct without an
ambient hypothesis asserting coproducts of the entire index shape. -/
theorem hasCoproduct_of_singleSupport (i₀ : I) (hF : ∀ i, i ≠ i₀ → IsZero (F i)) :
    HasCoproduct F :=
  HasColimit.mk
    { cocone := singleSupportCofan F i₀
      isColimit := singleSupportCofanIsColimit F i₀ hF }

end CategoryTheory.Limits
