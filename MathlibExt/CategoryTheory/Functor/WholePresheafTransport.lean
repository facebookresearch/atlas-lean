/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.CategoryTheory.Types.Basic

/-!
# Presheaf transformations transported along supplied equalities

The source and target presheaves and their equalities are supplied by the caller.
Transport preserves the entire transformation, its components and each element.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC w uP
open CategoryTheory
namespace CategoryTheory.Functor.WholePresheafTransport
variable {C : Type uC} [Category.{vC} C]

/-- Transport a given transformation along the supplied source and target equalities. -/
def transport {F F' G G' : C ⥤ Type w}
    (eF : F' = F) (eG : G' = G) (a : F ⟶ G) : F' ⟶ G' :=
  eqToHom eF ≫ a ≫ eqToHom eG.symm

/-- Transport preserves the complete given transformation by heterogeneous equality. -/
theorem transport_heq {F F' G G' : C ⥤ Type w}
    (eF : F' = F) (eG : G' = G) (a : F ⟶ G) : HEq (transport eF eG a) a := by
  cases eF
  cases eG
  simp only [transport, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Transport preserves the entire family of supplied transformations. -/
theorem transport_function_heq {F F' G G' : C ⥤ Type w}
    (eF : F' = F) (eG : G' = G) {P : Type uP} (a : P → (F ⟶ G)) :
    HEq (fun p => transport eF eG (a p)) a := by
  cases eF
  cases eG
  simp only [transport, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Transport preserves every whole coefficient function of the transformation. -/
theorem transport_app_heq {F F' G G' : C ⥤ Type w}
    (eF : F' = F) (eG : G' = G) (a : F ⟶ G) (c : C) :
    HEq ((transport eF eG a).app c) (a.app c) := by
  cases eF
  cases eG
  simp only [transport, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Transport a supplied element along the supplied presheaf equality. -/
def transportElement {F F' : C ⥤ Type w} (eF : F' = F) (c : C) (h : F.obj c) :
    F'.obj c := (eqToHom eF.symm).app c h

/-- Element transport preserves the actual given element. -/
theorem transportElement_heq {F F' : C ⥤ Type w} (eF : F' = F)
    (c : C) (h : F.obj c) : HEq (transportElement eF c h) h := by
  cases eF
  rfl

/-- Element transport preserves the entire supplied-element function. -/
theorem transportElement_function_heq {F F' : C ⥤ Type w} (eF : F' = F) (c : C) :
    HEq (transportElement eF c) (fun h : F.obj c => h) := by
  cases eF
  rfl
end CategoryTheory.Functor.WholePresheafTransport
