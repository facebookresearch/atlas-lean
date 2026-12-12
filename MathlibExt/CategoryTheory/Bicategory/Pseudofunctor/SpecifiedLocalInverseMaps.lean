/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverse

@[expose] public section

/-!
# Actual maps of a specified native local inverse

The SAME selected Hom inverse functors act on all target one- and
two-morphisms. Their actual counits compare the original forward image
with the supplied target cell. Both endpoint equalities are preserved;
no independent map or desired coherence witness is supplied.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

private theorem counit_naturality_retype
    {E : Type vB} [Category.{wB} E] {H : Type vC} [Category.{wC} H]
    (e : E ≌ H) (Q : E ⥤ H) (h : e.functor = Q) {f g : H} (α : f ⟶ g) :
    Q.map (e.inverse.map α) ≫
      (by rw [← h]; exact e.counitIso.app g : Q.obj (e.inverse.obj g) ≅ g).hom =
    (by rw [← h]; exact e.counitIso.app f : Q.obj (e.inverse.obj f) ≅ f).hom ≫ α := by
  cases h
  exact e.counitIso.hom.naturality α

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

/-- The same actual local equivalence with its literal reindexed original forward functor. -/
def forwardEquivalence (a b : C) : (D.obj a ⟶ D.obj b) ≌ (a ⟶ b) :=
  (D.homEquivalence a b).changeFunctor (eqToIso (D.hom_forward a b))

/-- The actual inverse Hom functor is the SAME supplied local equivalence inverse. -/
def homFunctor (a b : C) : (a ⟶ b) ⥤ (D.obj a ⟶ D.obj b) := (D.homEquivalence a b).inverse

/-- All actual target one- and two-cells form the specified inverse prelax functor. -/
def prelax : PrelaxFunctor C B where
  obj := D.obj
  map {a b} := (D.homFunctor a b).obj
  map₂ {a b} {_f _g} := (D.homFunctor a b).map
  map₂_id {a b} := (D.homFunctor a b).map_id
  map₂_comp {a b} {_f _g _h} := (D.homFunctor a b).map_comp

/-- The SAME actual local counit compares its full original forward image with the supplied target one-cell. -/
def mapIso {a b : C} (f : a ⟶ b) :
    (F.toPrelaxFunctor.mapFunctor (D.obj a) (D.obj b) ⋙
      Pseudofunctor.homReindex (D.obj_section a) (D.obj_section b)).obj (D.prelax.map f) ≅ f := by
  exact (D.forwardEquivalence a b).counitIso.app f

set_option backward.isDefEq.respectTransparency false in
/-- Every possibly noninvertible target two-cell retains the SAME actual local-counit naturality square. -/
theorem mapIso_naturality {a b : C} {f g : a ⟶ b} (α : f ⟶ g) :
    (F.toPrelaxFunctor.mapFunctor (D.obj a) (D.obj b) ⋙
      Pseudofunctor.homReindex (D.obj_section a) (D.obj_section b)).map (D.prelax.map₂ α) ≫
        (D.mapIso g).hom = (D.mapIso f).hom ≫ α := by
  exact (D.forwardEquivalence a b).counitIso.hom.naturality α

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
