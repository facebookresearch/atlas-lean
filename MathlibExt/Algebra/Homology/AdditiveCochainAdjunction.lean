/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Actual additive adjunctions on homological complexes

An ordinary adjunction between additive functors has its original unit and
counit in every complex degree. Native cochain composition and identity
isomorphisms place those maps in the actual prolongation functors. The
ordinary triangle identities then give an adjunction on the actual complex
categories. The degree formulas fix its maps without an assumed adjunction
or comparison isomorphism on complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.AdditiveAdjunction

universe uC vC uD vD w

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) {ι : Type w} (c : ComplexShape ι)

def unit : 𝟭 (HomologicalComplex D c) ⟶ L.mapHomologicalComplex c ⋙ F.mapHomologicalComplex c :=
  (Functor.mapHomologicalComplexIdIso D c).inv ≫
    adj.unit.mapHomologicalComplex c ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (L ⋙ F)) c).inv

def counit : F.mapHomologicalComplex c ⋙ L.mapHomologicalComplex c ⟶
    𝟭 (HomologicalComplex C c) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ L)) c).hom ≫
    adj.counit.mapHomologicalComplex c ≫
    (Functor.mapHomologicalComplexIdIso C c).hom

@[simp]
theorem unit_f (K : HomologicalComplex D c) (i : ι) :
    ((unit adj c).app K).f i = adj.unit.app (K.X i) := by
  change 𝟙 _ ≫ adj.unit.app (K.X i) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

@[simp]
theorem counit_f (K : HomologicalComplex C c) (i : ι) :
    ((counit adj c).app K).f i = adj.counit.app (K.X i) := by
  change 𝟙 _ ≫ adj.counit.app (K.X i) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The adjunction is built from the actual original degree maps. -/
def onComplexes : L.mapHomologicalComplex c ⊣ F.mapHomologicalComplex c where
  unit := unit adj c
  counit := counit adj c
  left_triangle_components K := by
    apply HomologicalComplex.hom_ext
    intro i
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      unit_f, counit_f, HomologicalComplex.id_f]
    exact adj.left_triangle_components (K.X i)
  right_triangle_components K := by
    apply HomologicalComplex.hom_ext
    intro i
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      unit_f, counit_f, HomologicalComplex.id_f]
    exact adj.right_triangle_components (K.X i)

@[simp]
theorem onComplexes_unit_f (K : HomologicalComplex D c) (i : ι) :
    ((onComplexes adj c).unit.app K).f i = adj.unit.app (K.X i) := unit_f adj c K i

@[simp]
theorem onComplexes_counit_f (K : HomologicalComplex C c) (i : ι) :
    ((onComplexes adj c).counit.app K).f i = adj.counit.app (K.X i) := counit_f adj c K i

end HomologicalComplex.AdditiveAdjunction
