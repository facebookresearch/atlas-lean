/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import MathlibExt.CategoryTheory.Abelian.Injective.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# Mapping injective resolutions

Let `C`, `D` be preadditive categories with zero objects, and suppose `D`
has homology. An additive functor `F : C → D` preserving homology and
injective objects carries an injective resolution of `Z` to one of `F(Z)`.
It also carries augmentation-compatible resolution morphisms to such morphisms.
-/

/-
Authorship of the adapted portions: @toskua, Avocado.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [Preadditive D]
  [CategoryWithHomology D]

/-- For preadditive `C`, `D` with zero objects and homology in `D`, let
additive `F : C → D` preserve homology and injectives. A resolution
map `φ : I → J` over `f : X → Y` then gives an injective-resolution
map `F(I) → F(J)` over `F(f)`, with the mapped cochain map and augmentation. -/
noncomputable def mapInjectiveResolutionHom (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [F.PreservesHomology]
    {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) :
    InjectiveResolution.Hom (F.mapInjectiveResolution I)
      (F.mapInjectiveResolution J) (F.map f) where
  hom := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom
  ι_f_zero_comp_hom_f_zero := by
    let H : CochainComplex C ℕ ⥤ CochainComplex D ℕ :=
      F.mapHomologicalComplex (ComplexShape.up ℕ)
    let S : C ⥤ CochainComplex C ℕ := HomologicalComplex.single C (ComplexShape.up ℕ) 0
    let S' : D ⥤ CochainComplex D ℕ := HomologicalComplex.single D (ComplexShape.up ℕ) 0
    let e : S ⋙ H ≅ F ⋙ S' :=
      HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0
    have hφ : I.ι ≫ φ.hom = S.map f ≫ J.ι := φ.ι_comp_hom
    have hn : S'.map (F.map f) ≫ e.inv.app Y = e.inv.app X ≫ H.map (S.map f) :=
      e.inv.naturality f
    have h : (e.inv.app X ≫ H.map I.ι) ≫ H.map φ.hom =
        S'.map (F.map f) ≫ (e.inv.app Y ≫ H.map J.ι) := by
      rw [Category.assoc, ← Functor.map_comp,
        hφ, Functor.map_comp, ← Category.assoc,
        ← hn,
        Category.assoc]
    change ((e.inv.app X ≫ H.map I.ι) ≫ H.map φ.hom).f 0 =
      (S'.map (F.map f) ≫ (e.inv.app Y ≫ H.map J.ι)).f 0
    exact HomologicalComplex.congr_hom h 0

@[simp]
theorem mapInjectiveResolutionHom_hom (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [F.PreservesHomology]
    {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) :
    (F.mapInjectiveResolutionHom φ).hom =
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom :=
  rfl

@[simp]
theorem mapInjectiveResolutionHom_id (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [F.PreservesHomology]
    {X : C} (I : InjectiveResolution X) :
    (F.mapInjectiveResolutionHom (InjectiveResolution.Hom.id I)).cast
        (F.map_id X) =
      InjectiveResolution.Hom.id (F.mapInjectiveResolution I) := by
  apply InjectiveResolution.Hom.ext
  exact (F.mapHomologicalComplex (ComplexShape.up ℕ)).map_id I.cocomplex

@[simp]
theorem mapInjectiveResolutionHom_comp (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [F.PreservesHomology]
    {X Y Z : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {K : InjectiveResolution Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (φ : InjectiveResolution.Hom I J f)
    (ψ : InjectiveResolution.Hom J K g) :
    (F.mapInjectiveResolutionHom (φ.comp ψ)).cast (F.map_comp f g) =
      (F.mapInjectiveResolutionHom φ).comp (F.mapInjectiveResolutionHom ψ) := by
  apply InjectiveResolution.Hom.ext
  exact (F.mapHomologicalComplex (ComplexShape.up ℕ)).map_comp φ.hom ψ.hom

end CategoryTheory.Functor

end
