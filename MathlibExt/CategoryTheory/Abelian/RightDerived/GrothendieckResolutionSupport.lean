/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Original resolution readers and Grothendieck acyclic support

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories.
An injective resolution `I` of `X` computes `Rⁿ(F ⋙ G)(X)` through the homology of
`G(F(I))`. The native composition comparison transports the degree-zero augmentation and
the reader square for every lift between the original resolutions.

If `F` sends injective objects to `G`-acyclic objects, every injective resolution of
`F(Iⁱ)` has zero positive homology after applying `G`. Its degree-zero reader is invertible
when `G` is left exact. These are termwise support and normalized-reader statements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory.InjectiveResolution

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasInjectiveResolutions D]
variable {E : Type u₃} [Category.{v₃} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- Every resolution of an original mapped injective term has zero positive `G`-homology
under the source-injective `G`-acyclicity condition. -/
theorem isZero_homology_mapped_injective_term
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (q : ℕ)
    (J : InjectiveResolution (F.obj (I.cocomplex.X q))) (p : ℕ) :
    IsZero (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).homology
      (p + 1)) := by
  exact IsZero.of_iso (hA (I.cocomplex.X q) p)
    (J.isoRightDerivedObj G (p + 1)).symm

/-- The positive derived coefficient map on any lift between original resolution terms
is zero under source-injective acyclicity. -/
theorem rightDerived_map_mapped_injective_terms_eq_zero
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (q p : ℕ) :
    (G.rightDerived (p + 1)).map (F.map (φ.f q)) = 0 := by
  exact (hA (I.cocomplex.X q) p).eq_of_src _ _

/-- A cochain map out of a resolved mapped injective term induces zero positive
`G`-homology, without a condition on its target complex. -/
theorem homologyMap_mapped_injective_term_eq_zero
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (q : ℕ)
    (J : InjectiveResolution (F.obj (I.cocomplex.X q)))
    {K : CochainComplex D ℕ} (ψ : J.cocomplex ⟶ K) (p : ℕ) :
    HomologicalComplex.homologyMap
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) (p + 1) = 0 := by
  exact (isZero_homology_mapped_injective_term F G hA I q J p).eq_of_src _ _

/-- A resolved mapped injective term has its original degree-zero augmentation as an
invertible homology reader, and has zero positive `G`-homology. -/
theorem mapped_injective_term_column_computation
    [PreservesFiniteLimits G]
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (q : ℕ)
    (J : InjectiveResolution (F.obj (I.cocomplex.X q))) :
    IsIso (J.toRightDerivedZero' G ≫ (CochainComplex.isoHomologyπ₀ _).hom) ∧
      ∀ p : ℕ, IsZero (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).homology (p + 1)) := by
  exact ⟨inferInstance, fun p => isZero_homology_mapped_injective_term F G hA I q J p⟩

/-- The native model reader for `Rⁿ(F ⋙ G)` commutes with a lift between the original
injective resolutions after identifying the mapped complex with `G(F(I))`. -/
theorem composite_mapped_resolution_reader_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map f ≫
        ((J.isoRightDerivedObj (F ⋙ G) n).hom ≫
          (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
              (ComplexShape.up ℕ)).inv.app J.cocomplex)) =
      ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℕ)).inv.app I.cocomplex)) ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) := by
  let H := HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)
  have hn := InjectiveResolution.isoRightDerivedObj_hom_naturality
    f I J φ hφ (F ⋙ G) n
  change ((F ⋙ G).rightDerived n).map f ≫ (J.isoRightDerivedObj (F ⋙ G) n).hom =
    (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
      H.map (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℕ)).map φ) at hn
  change ((F ⋙ G).rightDerived n).map f ≫
      ((J.isoRightDerivedObj (F ⋙ G) n).hom ≫ H.map (e.inv.app J.cocomplex)) =
    ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫ H.map (e.inv.app I.cocomplex)) ≫
      H.map ((F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
  calc
    _ = (((F ⋙ G).rightDerived n).map f ≫
        (J.isoRightDerivedObj (F ⋙ G) n).hom) ≫ H.map (e.inv.app J.cocomplex) :=
      (Category.assoc _ _ _).symm
    _ = ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        H.map (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) ≫
          H.map (e.inv.app J.cocomplex) := by rw [hn]
    _ = (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        H.map (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℕ)).map φ ≫
          e.inv.app J.cocomplex) := by rw [Category.assoc, ← H.map_comp]
    _ = (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        H.map (e.inv.app I.cocomplex ≫
          (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) := by
      rw [e.inv.naturality φ]
    _ = _ := by rw [H.map_comp, Category.assoc]

/-- The composite degree-zero reader sends the original augmentation to the same
homology class in `G(F(I))`. -/
theorem composite_mapped_resolution_zero_reader
    {X : C} (I : InjectiveResolution X) :
    (F ⋙ G).toRightDerivedZero.app X ≫
        ((I.isoRightDerivedObj (F ⋙ G) 0).hom ≫
          (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) 0).map
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
              (ComplexShape.up ℕ)).inv.app I.cocomplex)) =
      I.toRightDerivedZero' (F ⋙ G) ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) 0).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℕ)).inv.app I.cocomplex) := by
  rw [I.toRightDerivedZero_eq (F ⋙ G), Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- For left-exact `F` and `G`, the normalized degree-zero reader into the homology
of the original mapped composite resolution is invertible. -/
theorem isIso_composite_mapped_resolution_zero_reader
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    {X : C} (I : InjectiveResolution X) :
    IsIso (I.toRightDerivedZero' (F ⋙ G) ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
      (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) 0).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℕ)).inv.app I.cocomplex)) := by
  infer_instance

end CategoryTheory.InjectiveResolution
