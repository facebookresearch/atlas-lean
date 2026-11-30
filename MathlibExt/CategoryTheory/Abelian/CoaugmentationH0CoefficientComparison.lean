/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.CoaugmentationCoefficientNaturality
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Selected-kernel H0 comparison under coefficient transformations

The actual coefficient cochain map intertwines the existing H0 comparisons. Its forward
and decoded forms use only source exactness, source monicity and preservation of the
selected degree-zero kernels. A structural isomorphism between coefficient functors
transports precisely that preservation hypothesis, so the mixed comparison needs it
only for the first functor. Native homology and single-complex maps remain the engines.
-/

@[expose] public section
noncomputable section
universe u v u' v'
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The selected-kernel H0 comparison transported to an actual cochain model. -/
def transportedCoaugmentationH0Iso (F : C ⥤ D) [F.Additive]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (hExact : (ShortComplex.mk (ι.f 0) (I.d 0 1)
      (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
    (hMono : Mono (ι.f 0)) [PreservesLimit (parallelPair (I.d 0 1) 0) F]
    (K : CochainComplex D ℕ)
    (e : K ≅ (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) :
    F.obj X ≅ K.homology 0 :=
  F.mappedCoaugmentationH0Iso I ι hExact hMono ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).mapIso e.symm

/-- Model transport retains the already-constructed raw class map as its forward morphism. -/
theorem transportedCoaugmentationH0Iso_hom (F : C ⥤ D) [F.Additive]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (hExact : (ShortComplex.mk (ι.f 0) (I.d 0 1)
      (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
    (hMono : Mono (ι.f 0)) [PreservesLimit (parallelPair (I.d 0 1) 0) F]
    (K : CochainComplex D ℕ)
    (e : K ≅ (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) :
    (F.transportedCoaugmentationH0Iso I ι hExact hMono K e).hom =
      F.transportedCoaugmentationClassMap I ι K e := by
  change (F.mappedCoaugmentationH0Iso I ι hExact hMono).hom ≫
    HomologicalComplex.homologyMap e.inv 0 = _
  rw [mappedCoaugmentationH0Iso_hom, transportedCoaugmentationClassMap_eq]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (γ : F ⟶ G) {X : C} (I : CochainComplex C ℕ)
  (ι : (CochainComplex.single₀ C).obj X ⟶ I)
  (hExact : (ShortComplex.mk (ι.f 0) (I.d 0 1)
    (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
  (hMono : Mono (ι.f 0))
  [PreservesLimit (parallelPair (I.d 0 1) 0) F]
  [PreservesLimit (parallelPair (I.d 0 1) 0) G]

/-- The two selected-kernel H0 comparisons commute with the actual coefficient cochain map. -/
@[reassoc]
theorem mappedCoaugmentationH0Iso_naturality :
    γ.app X ≫ (G.mappedCoaugmentationH0Iso I ι hExact hMono).hom =
      (F.mappedCoaugmentationH0Iso I ι hExact hMono).hom ≫
        HomologicalComplex.homologyMap
          ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 := by
  rw [Functor.mappedCoaugmentationH0Iso_hom, Functor.mappedCoaugmentationH0Iso_hom]
  exact γ.mappedCoaugmentationClassMap_naturality I ι

/-- Decoding the native coefficient map between H0 groups recovers its coefficient component. -/
theorem mappedCoaugmentationH0Iso_conjugate :
    (F.mappedCoaugmentationH0Iso I ι hExact hMono).hom ≫
        HomologicalComplex.homologyMap
          ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 ≫
        (G.mappedCoaugmentationH0Iso I ι hExact hMono).inv = γ.app X := by
  rw [← Category.assoc, ← γ.mappedCoaugmentationH0Iso_naturality I ι hExact hMono,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse comparison is natural for arbitrary coefficient transformations. -/
@[reassoc]
theorem mappedCoaugmentationH0Iso_inv_naturality :
    HomologicalComplex.homologyMap
        ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 ≫
        (G.mappedCoaugmentationH0Iso I ι hExact hMono).inv =
      (F.mappedCoaugmentationH0Iso I ι hExact hMono).inv ≫ γ.app X := by
  let e := F.mappedCoaugmentationH0Iso I ι hExact hMono
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, γ.mappedCoaugmentationH0Iso_conjugate I ι hExact hMono,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The coefficient H0 arrow is conjugate to the actual coefficient component. -/
theorem mappedCoaugmentationH0Iso_homologyMap :
    HomologicalComplex.homologyMap
        ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 =
      (F.mappedCoaugmentationH0Iso I ι hExact hMono).inv ≫ γ.app X ≫
        (G.mappedCoaugmentationH0Iso I ι hExact hMono).hom := by
  apply (cancel_mono (G.mappedCoaugmentationH0Iso I ι hExact hMono).inv).mp
  rw [mappedCoaugmentationH0Iso_inv_naturality, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Sequential coefficient transformations retain their ordinary component composition on H0. -/
theorem mappedCoaugmentationH0Iso_comp {H : C ⥤ D} [H.Additive]
    [PreservesLimit (parallelPair (I.d 0 1) 0) H] (δ : G ⟶ H) :
    (F.mappedCoaugmentationH0Iso I ι hExact hMono).hom ≫
        HomologicalComplex.homologyMap
          ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 ≫
        HomologicalComplex.homologyMap
          ((δ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 ≫
        (H.mappedCoaugmentationH0Iso I ι hExact hMono).inv = γ.app X ≫ δ.app X := by
  rw [← Category.assoc, ← γ.mappedCoaugmentationH0Iso_naturality I ι hExact hMono,
    Category.assoc, ← Category.assoc,
    ← δ.mappedCoaugmentationH0Iso_naturality I ι hExact hMono,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The two transported selected-kernel comparisons are natural for an actual model square. -/
theorem transportedCoaugmentationH0Iso_naturality
    (K L : CochainComplex D ℕ)
    (eF : K ≅ (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I)
    (eG : L ≅ (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I)
    (f : K ⟶ L)
    (h : eF.inv ≫ f = (γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I ≫ eG.inv) :
    γ.app X ≫ (G.transportedCoaugmentationH0Iso I ι hExact hMono L eG).hom =
      (F.transportedCoaugmentationH0Iso I ι hExact hMono K eF).hom ≫
        HomologicalComplex.homologyMap f 0 := by
  rw [Functor.transportedCoaugmentationH0Iso_hom,
    Functor.transportedCoaugmentationH0Iso_hom]
  exact γ.transportedCoaugmentationClassMap_naturality I ι K L eF eG f h

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (e : F ≅ G) {X : C} (I : CochainComplex C ℕ)
  (ι : (CochainComplex.single₀ C).obj X ⟶ I)
  (hExact : (ShortComplex.mk (ι.f 0) (I.d 0 1)
    (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
  (hMono : Mono (ι.f 0))
  [PreservesLimit (parallelPair (I.d 0 1) 0) F]

/-- A structural coefficient isomorphism transports the selected kernel and gives the mixed
H0 comparison. No preservation condition is supplied for the second functor. -/
def coefficientCoaugmentationH0Iso :
    F.obj X ≅ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology 0 :=
  let _ : PreservesLimit (parallelPair (I.d 0 1) 0) G :=
    preservesLimit_of_natIso (parallelPair (I.d 0 1) 0) e
  e.app X ≪≫ G.mappedCoaugmentationH0Iso I ι hExact hMono

/-- The mixed comparison retains the actual coefficient map followed by the raw H0 class map. -/
theorem coefficientCoaugmentationH0Iso_hom :
    (e.coefficientCoaugmentationH0Iso I ι hExact hMono).hom =
      e.hom.app X ≫ G.mappedCoaugmentationClassMap I ι := rfl

/-- The mixed comparison also equals the native homology image of the coefficient isomorphism. -/
theorem coefficientCoaugmentationH0Iso_eq_native :
    e.coefficientCoaugmentationH0Iso I ι hExact hMono =
      F.mappedCoaugmentationH0Iso I ι hExact hMono ≪≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).mapIso
          ((e.mapHomologicalComplex (ComplexShape.up ℕ)).app I) := by
  apply Iso.ext
  change e.hom.app X ≫ G.mappedCoaugmentationClassMap I ι =
    (F.mappedCoaugmentationH0Iso I ι hExact hMono).hom ≫
      HomologicalComplex.homologyMap
        ((e.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0
  rw [Functor.mappedCoaugmentationH0Iso_hom]
  exact e.hom.mappedCoaugmentationClassMap_naturality I ι

/-- A mixed coefficient H0 comparison is natural for an actual input coaugmentation square. -/
theorem coefficientCoaugmentationH0Iso_naturality {Y : C} (J : CochainComplex C ℕ)
    (κ : (CochainComplex.single₀ C).obj Y ⟶ J)
    (hExactJ : (ShortComplex.mk (κ.f 0) (J.d 0 1)
      (by rw [κ.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
    (hMonoJ : Mono (κ.f 0)) [PreservesLimit (parallelPair (J.d 0 1) 0) F]
    (f : X ⟶ Y) (g : I ⟶ J) (h : ι.f 0 ≫ g.f 0 = f ≫ κ.f 0) :
    F.map f ≫ (e.coefficientCoaugmentationH0Iso J κ hExactJ hMonoJ).hom =
      (e.coefficientCoaugmentationH0Iso I ι hExact hMono).hom ≫
        HomologicalComplex.homologyMap
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 := by
  rw [coefficientCoaugmentationH0Iso_hom, coefficientCoaugmentationH0Iso_hom,
    ← Category.assoc, e.hom.naturality f, Category.assoc,
    G.mappedCoaugmentationClassMap_naturality I J ι κ f g h, ← Category.assoc]

/-- Composition of structural coefficient isomorphisms agrees with native homology transport. -/
theorem coefficientCoaugmentationH0Iso_comp {H : C ⥤ D} [H.Additive] (e' : G ≅ H) :
    (e ≪≫ e').coefficientCoaugmentationH0Iso I ι hExact hMono =
      e.coefficientCoaugmentationH0Iso I ι hExact hMono ≪≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).mapIso
          ((e'.mapHomologicalComplex (ComplexShape.up ℕ)).app I) := by
  apply Iso.ext
  rw [coefficientCoaugmentationH0Iso_hom, coefficientCoaugmentationH0Iso_hom]
  change (e.hom.app X ≫ e'.hom.app X) ≫ H.mappedCoaugmentationClassMap I ι =
    (e.hom.app X ≫ G.mappedCoaugmentationClassMap I ι) ≫
      HomologicalComplex.homologyMap
        ((e'.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0
  rw [Category.assoc, e'.hom.mappedCoaugmentationClassMap_naturality I ι,
    ← Category.assoc]

end CategoryTheory.NatIso
