/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.Injective.MapResolution
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPrecompositionCoherence

/-!
# Composition of mapped injective-resolution data

Directly mapping a supplied injective resolution by a composite functor and
successively mapping it gives augmentation-compatible comparison maps in both
directions. They are the native complex-composition isomorphism and its inverse.
The forward comparison is natural for actual resolution lifts, and its two
triple-functor composites agree after the native functor associator.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

attribute [local instance 100] Functor.preservesFiniteLimits_of_preservesHomology
  Functor.preservesFiniteColimits_of_preservesHomology

universe uC vC uD vD uE vE uK vK

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {K : Type uK} [Category.{vK} K] [Abelian K]

variable (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  (G : D ⥤ E) [G.Additive] [G.PreservesHomology] [G.PreservesInjectiveObjects]

/-- The native composition comparison carries the direct mapped resolution to
the successively mapped resolution, preserving the actual coaugmentation. -/
def mapInjectiveResolutionCompHom {X : C} (I : InjectiveResolution X) :
    InjectiveResolution.Hom ((F ⋙ G).mapInjectiveResolution I)
      (G.mapInjectiveResolution (F.mapInjectiveResolution I)) (𝟙 ((F ⋙ G).obj X)) where
  hom := (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
    (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).inv.app I.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    change (((F ⋙ G).mapInjectiveResolution I).ι ≫
        (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
          (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).inv.app I.cocomplex).f 0 =
      ((CochainComplex.single₀ E).map (𝟙 ((F ⋙ G).obj X)) ≫
        (G.mapInjectiveResolution (F.mapInjectiveResolution I)).ι).f 0
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact HomologicalComplex.congr_hom (mapCochainCoaugmentation_comp F G I.ι) 0

/-- The inverse native composition comparison also preserves coaugmentation;
no choice of a descent or additional resolution is used. -/
def mapInjectiveResolutionCompInvHom {X : C} (I : InjectiveResolution X) :
    InjectiveResolution.Hom (G.mapInjectiveResolution (F.mapInjectiveResolution I))
      ((F ⋙ G).mapInjectiveResolution I) (𝟙 ((F ⋙ G).obj X)) where
  hom := (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
    (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).hom.app I.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    let e := (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).app I.cocomplex
    have h : ((F ⋙ G).mapInjectiveResolution I).ι ≫ e.inv =
        (G.mapInjectiveResolution (F.mapInjectiveResolution I)).ι :=
      mapCochainCoaugmentation_comp F G I.ι
    have hi : (G.mapInjectiveResolution (F.mapInjectiveResolution I)).ι ≫ e.hom =
        ((F ⋙ G).mapInjectiveResolution I).ι := by
      calc
        _ = (((F ⋙ G).mapInjectiveResolution I).ι ≫ e.inv) ≫ e.hom :=
          congrArg (fun a => a ≫ e.hom) h.symm
        _ = _ := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change ((G.mapInjectiveResolution (F.mapInjectiveResolution I)).ι ≫ e.hom).f 0 =
      ((CochainComplex.single₀ E).map (𝟙 ((F ⋙ G).obj X)) ≫
        ((F ⋙ G).mapInjectiveResolution I).ι).f 0
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact HomologicalComplex.congr_hom hi 0

/-- Mapping an actual resolution lift directly or successively commutes with
the canonical comparison of the two mapped-resolution data. -/
theorem mapInjectiveResolutionCompHom_naturality {X Y : C}
    {I : InjectiveResolution X} {I' : InjectiveResolution Y} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom I I' f) :
    ((F ⋙ G).mapInjectiveResolutionHom φ).hom ≫
        (mapInjectiveResolutionCompHom F G I').hom =
      (mapInjectiveResolutionCompHom F G I).hom ≫
        (G.mapInjectiveResolutionHom (F.mapInjectiveResolutionHom φ)).hom :=
  (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
    (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).inv.naturality φ.hom

variable (H : E ⥤ K) [H.Additive] [H.PreservesHomology] [H.PreservesInjectiveObjects]

/-- The two canonical routes from a directly mapped triple composite to three
successive mapped resolutions agree after the native functor associator. -/
theorem mapInjectiveResolutionCompHom_associativity {X : C} (I : InjectiveResolution X) :
    (mapInjectiveResolutionCompHom (F ⋙ G) H I).hom ≫
        (H.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (mapInjectiveResolutionCompHom F G I).hom =
      ((NatIso.mapHomologicalComplex (Functor.associator F G H)
        (ComplexShape.up ℕ)).app I.cocomplex).hom ≫
        (mapInjectiveResolutionCompHom F (G ⋙ H) I).hom ≫
          (mapInjectiveResolutionCompHom G H (F.mapInjectiveResolution I)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change 𝟙 _ ≫ H.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  simp only [Category.id_comp]

end CategoryTheory.Functor
