/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.CoaugmentationH0Comparison
public import Mathlib.Algebra.Homology.Additive

/-!
# Coefficient naturality of mapped coaugmentations

A natural transformation between additive functors induces its native cochain map.
The actual single-complex comparison transports the source coaugmentation. Its mapped
cycle and H0 class commute with the coefficient transformation, independently of
invertibility, exactness or preservation of kernels. Input cochain maps and composition
of coefficient transformations retain these same cycle and class equations.
-/

@[expose] public section
noncomputable section
universe u v u' v'
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Map a coaugmentation using the native comparison with the single object complex. -/
def coefficientMappedCoaugmentation (F : C ⥤ D) [F.Additive]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I) :
    (CochainComplex.single₀ D).obj (F.obj X) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I :=
  (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app X ≫
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map ι

/-- The mapped coaugmentation has the actual mapped source arrow in degree zero. -/
theorem coefficientMappedCoaugmentation_f_zero (F : C ⥤ D) [F.Additive]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I) :
    (F.coefficientMappedCoaugmentation I ι).f 0 = F.map (ι.f 0) := by
  dsimp only [coefficientMappedCoaugmentation]
  rw [HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp only [CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv,
    F.map_id, Category.id_comp]

/-- Transport a raw coaugmentation class to an actual cochain model before any H0 Iso. -/
def transportedCoaugmentationClassMap (F : C ⥤ D) [F.Additive]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (K : CochainComplex D ℕ)
    (e : K ≅ (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) :
    F.obj X ⟶ K.homology 0 :=
  F.mappedCoaugmentationCycle I ι ≫ HomologicalComplex.cyclesMap e.inv 0 ≫ K.homologyπ 0

/-- The transported raw cycle projects to the native homology image of the original class. -/
theorem transportedCoaugmentationClassMap_eq (F : C ⥤ D) [F.Additive]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (K : CochainComplex D ℕ)
    (e : K ≅ (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) :
    F.transportedCoaugmentationClassMap I ι K e =
      F.mappedCoaugmentationClassMap I ι ≫ HomologicalComplex.homologyMap e.inv 0 := by
  dsimp only [transportedCoaugmentationClassMap, mappedCoaugmentationClassMap]
  rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (γ : F ⟶ G) {X : C} (I : CochainComplex C ℕ)
  (ι : (CochainComplex.single₀ C).obj X ⟶ I)

/-- The actual mapped coaugmentations commute with the native coefficient cochain map. -/
theorem coefficientMappedCoaugmentation_naturality :
    (CochainComplex.single₀ D).map (γ.app X) ≫ G.coefficientMappedCoaugmentation I ι =
      F.coefficientMappedCoaugmentation I ι ≫
        (γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I := by
  let eF := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).app X
  let eG := (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℕ) 0).app X
  have hs : eF.inv ≫
      (γ.mapHomologicalComplex (ComplexShape.up ℕ)).app ((CochainComplex.single₀ C).obj X) =
        (CochainComplex.single₀ D).map (γ.app X) ≫ eG.inv := by
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
    change eF.inv ≫ (eF.hom ≫ (CochainComplex.single₀ D).map (γ.app X) ≫ eG.inv) = _
    rw [Iso.inv_hom_id_assoc]
  symm
  change (eF.inv ≫ (F.mapHomologicalComplex (ComplexShape.up ℕ)).map ι) ≫
    (γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I =
      (CochainComplex.single₀ D).map (γ.app X) ≫
        (eG.inv ≫ (G.mapHomologicalComplex (ComplexShape.up ℕ)).map ι)
  rw [Category.assoc, NatTrans.mapHomologicalComplex_naturality,
    ← Category.assoc, hs, Category.assoc]

/-- Coefficient naturality of the raw cycle needs no kernel-preservation hypothesis. -/
@[reassoc]
theorem mappedCoaugmentationCycle_naturality :
    γ.app X ≫ G.mappedCoaugmentationCycle I ι =
      F.mappedCoaugmentationCycle I ι ≫ HomologicalComplex.cyclesMap
        ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 := by
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  apply (cancel_mono (K.iCycles 0)).mp
  simp only [Category.assoc, Functor.mappedCoaugmentationCycle_i,
    HomologicalComplex.cyclesMap_i, Functor.mappedCoaugmentationCycle_i_assoc]
  change γ.app X ≫ G.map (ι.f 0) = F.map (ι.f 0) ≫ γ.app (I.X 0)
  exact (γ.naturality (ι.f 0)).symm

/-- The H0 class of a mapped coaugmentation is natural in the additive coefficient functor. -/
@[reassoc]
theorem mappedCoaugmentationClassMap_naturality :
    γ.app X ≫ G.mappedCoaugmentationClassMap I ι =
      F.mappedCoaugmentationClassMap I ι ≫ HomologicalComplex.homologyMap
        ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 := by
  dsimp only [Functor.mappedCoaugmentationClassMap]
  rw [← Category.assoc, γ.mappedCoaugmentationCycle_naturality,
    Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc]

/-- Changing the input cochain and then its coefficients gives the same raw cycle route. -/
theorem mappedCoaugmentationCycle_interchange (J : CochainComplex C ℕ) (g : I ⟶ J) :
    F.mappedCoaugmentationCycle I ι ≫
        HomologicalComplex.cyclesMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 ≫
        HomologicalComplex.cyclesMap ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app J) 0 =
      γ.app X ≫ G.mappedCoaugmentationCycle I ι ≫
        HomologicalComplex.cyclesMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 := by
  have h := congrArg (fun a => HomologicalComplex.cyclesMap a 0)
    (NatTrans.mapHomologicalComplex_naturality γ g)
  simp only [HomologicalComplex.cyclesMap_comp] at h
  rw [Category.assoc, h, ← Category.assoc,
    ← γ.mappedCoaugmentationCycle_naturality, Category.assoc]

/-- The same input/coefficient interchange preserves the actual homology class. -/
theorem mappedCoaugmentationClassMap_interchange (J : CochainComplex C ℕ) (g : I ⟶ J) :
    F.mappedCoaugmentationClassMap I ι ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 ≫
        HomologicalComplex.homologyMap ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app J) 0 =
      γ.app X ≫ G.mappedCoaugmentationClassMap I ι ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 := by
  have h := congrArg (fun a => HomologicalComplex.homologyMap a 0)
    (NatTrans.mapHomologicalComplex_naturality γ g)
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [Category.assoc, h, ← Category.assoc,
    ← γ.mappedCoaugmentationClassMap_naturality, Category.assoc]

/-- Composition of coefficient transformations acts on the same preformed coaugmentation cycle. -/
theorem mappedCoaugmentationCycle_comp {H : C ⥤ D} [H.Additive] (δ : G ⟶ H) :
    F.mappedCoaugmentationCycle I ι ≫ HomologicalComplex.cyclesMap
        (((γ ≫ δ).mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 =
      (γ.app X ≫ δ.app X) ≫ H.mappedCoaugmentationCycle I ι := by
  rw [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
    HomologicalComplex.cyclesMap_comp, ← Category.assoc,
    ← γ.mappedCoaugmentationCycle_naturality, Category.assoc,
    ← δ.mappedCoaugmentationCycle_naturality, ← Category.assoc]

/-- Composition of coefficients preserves the actual H0 class, not an inverse-chosen class. -/
theorem mappedCoaugmentationClassMap_comp {H : C ⥤ D} [H.Additive] (δ : G ⟶ H) :
    F.mappedCoaugmentationClassMap I ι ≫ HomologicalComplex.homologyMap
        (((γ ≫ δ).mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0 =
      (γ.app X ≫ δ.app X) ≫ H.mappedCoaugmentationClassMap I ι := by
  rw [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
    HomologicalComplex.homologyMap_comp, ← Category.assoc,
    ← γ.mappedCoaugmentationClassMap_naturality, Category.assoc,
    ← δ.mappedCoaugmentationClassMap_naturality, ← Category.assoc]

/-- Coefficient changes commute with actual cochain-model transport from an input square.
The comparison hypothesis is on the cochain maps, not on their homology outputs. -/
theorem transportedCoaugmentationClassMap_naturality
    (K L : CochainComplex D ℕ)
    (eF : K ≅ (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I)
    (eG : L ≅ (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I)
    (f : K ⟶ L)
    (h : eF.inv ≫ f = (γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I ≫ eG.inv) :
    γ.app X ≫ G.transportedCoaugmentationClassMap I ι L eG =
      F.transportedCoaugmentationClassMap I ι K eF ≫ HomologicalComplex.homologyMap f 0 := by
  rw [Functor.transportedCoaugmentationClassMap_eq,
    Functor.transportedCoaugmentationClassMap_eq, ← Category.assoc,
    γ.mappedCoaugmentationClassMap_naturality, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← h,
    HomologicalComplex.homologyMap_comp, ← Category.assoc]

end CategoryTheory.NatTrans
