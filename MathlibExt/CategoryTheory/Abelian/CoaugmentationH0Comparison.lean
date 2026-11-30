/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.CoaugmentationCycles
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coaugmentation classes and selected-kernel H0 comparison

An additive functor maps a coaugmentation to a degree-zero cycle. Its homology projection
is the class map, constructed before any invertibility statement. If the original
coaugmentation is monic and exact at degree zero, preserving only that differential's kernel
makes the mapped cycle a kernel inclusion. This derives monicity of the mapped arrow and
identifies the original object's image with H0.

Actual coaugmentation squares give cycle and class naturality. The construction applies to
arbitrary diagrams and reindexing, with independent category and diagram universes. No
injective objects, positive-degree exactness, homology preservation or global exactness of the
functor is required.
-/

@[expose] public section

noncomputable section

universe u v u' v' uJ vJ uK vK

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The image of a coaugmentation gives its actual degree-zero homology class. -/
def mappedCoaugmentationClassMap {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I) :
    F.obj X ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology 0 :=
  F.mappedCoaugmentationCycle I ι ≫
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homologyπ 0

/-- A genuine coaugmentation square gives naturality of its mapped H0 class. -/
@[reassoc]
theorem mappedCoaugmentationClassMap_naturality {X Y : C}
    (I J : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (κ : (CochainComplex.single₀ C).obj Y ⟶ J)
    (f : X ⟶ Y) (g : I ⟶ J) (h : ι.f 0 ≫ g.f 0 = f ≫ κ.f 0) :
    F.map f ≫ F.mappedCoaugmentationClassMap J κ =
      F.mappedCoaugmentationClassMap I ι ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 := by
  dsimp only [mappedCoaugmentationClassMap]
  rw [← Category.assoc, mappedCoaugmentationCycle_naturality F I J ι κ f g h,
    Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc]

section SelectedKernel

variable {X : C} (I : CochainComplex C ℕ)
  (ι : (CochainComplex.single₀ C).obj X ⟶ I)
  (hExact : (ShortComplex.mk (ι.f 0) (I.d 0 1)
    (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
  (hMono : Mono (ι.f 0))
  [PreservesLimit (parallelPair (I.d 0 1) 0) F]

/-- An exact monic coaugmentation is still a kernel after a functor preserving this kernel.
Monicity of the mapped coaugmentation is derived from the mapped limiting fork. -/
theorem mappedCoaugmentationCycle_isIso : IsIso (F.mappedCoaugmentationCycle I ι) := by
  let _ : Mono (ι.f 0) := hMono
  let S := ShortComplex.mk (ι.f 0) (I.d 0 1)
    (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])
  have hS : S.Exact := hExact
  let c : KernelFork (I.d 0 1) := KernelFork.ofι S.f S.zero
  have hc : IsLimit (c.map F) := KernelFork.mapIsLimit c hS.fIsKernel F
  have hMappedMono : Mono (F.map (ι.f 0)) := by
    simpa only [KernelFork.map_ι] using (Fork.IsLimit.mono hc)
  have hMappedExact : (S.map F).Exact :=
    hS.map_of_mono_of_preservesKernel F hMono inferInstance
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  change IsIso (K.liftCycles (F.map (ι.f 0)) 1 (by simp) _)
  apply (CochainComplex.isIso_liftCycles_iff K (F.map (ι.f 0)) _).2
  refine ⟨?_, hMappedMono⟩
  change (S.map F).Exact
  exact hMappedExact

/-- Selected-kernel preservation identifies mapped coaugmentation classes with H0. -/
theorem mappedCoaugmentationClassMap_isIso :
    IsIso (F.mappedCoaugmentationClassMap I ι) := by
  let _ : IsIso (F.mappedCoaugmentationCycle I ι) :=
    F.mappedCoaugmentationCycle_isIso I ι hExact hMono
  dsimp only [mappedCoaugmentationClassMap]
  infer_instance

/-- The H0 comparison has the already-constructed coaugmentation class as its forward map. -/
def mappedCoaugmentationH0Iso :
    F.obj X ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology 0 :=
  let _ : IsIso (F.mappedCoaugmentationClassMap I ι) :=
    F.mappedCoaugmentationClassMap_isIso I ι hExact hMono
  asIso (F.mappedCoaugmentationClassMap I ι)

/-- The conditional H0 isomorphism retains the actual raw cycle projection. -/
theorem mappedCoaugmentationH0Iso_hom :
    (F.mappedCoaugmentationH0Iso I ι hExact hMono).hom =
      F.mappedCoaugmentationClassMap I ι := rfl

end SelectedKernel

section Diagrams

variable {J : Type uJ} [Category.{vJ} J]
  (X : J ⥤ C) (I : J ⥤ CochainComplex C ℕ)
  (ι : X ⋙ CochainComplex.single₀ C ⟶ I)

private theorem coaugmentationDiagramSquare {i j : J} (f : i ⟶ j) :
    (ι.app i).f 0 ≫ (I.map f).f 0 = X.map f ≫ (ι.app j).f 0 := by
  have h := HomologicalComplex.congr_hom (ι.naturality f) 0
  simpa only [Functor.comp_map, HomologicalComplex.comp_f,
    CochainComplex.single₀_map_f_zero] using h.symm

/-- A coaugmentation diagram gives its natural family of actual mapped degree-zero cycles. -/
def mappedCoaugmentationCyclesNatTrans :
    X ⋙ F ⟶ I ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.cyclesFunctor D (ComplexShape.up ℕ) 0 where
  app j := F.mappedCoaugmentationCycle (I.obj j) (ι.app j)
  naturality {i j} f := by
    exact F.mappedCoaugmentationCycle_naturality (I.obj i) (I.obj j)
      (ι.app i) (ι.app j) (X.map f) (I.map f)
      (coaugmentationDiagramSquare X I ι f)

/-- Projecting the natural family of actual cycles gives its coaugmentation H0 class map. -/
def mappedCoaugmentationH0NatTrans :
    X ⋙ F ⟶ I ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0 where
  app j := F.mappedCoaugmentationClassMap (I.obj j) (ι.app j)
  naturality {i j} f := by
    exact F.mappedCoaugmentationClassMap_naturality (I.obj i) (I.obj j)
      (ι.app i) (ι.app j) (X.map f) (I.map f)
      (coaugmentationDiagramSquare X I ι f)

/-- The natural H0 map is the already-formed cycle family followed by native homology projection. -/
theorem mappedCoaugmentationH0NatTrans_eq_cycles :
    F.mappedCoaugmentationH0NatTrans X I ι =
      F.mappedCoaugmentationCyclesNatTrans X I ι ≫
        (Functor.associator I (F.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.cyclesFunctor D (ComplexShape.up ℕ) 0)).inv ≫
        whiskerLeft (I ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.natTransHomologyπ D (ComplexShape.up ℕ) 0) ≫
        (Functor.associator I (F.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)).hom := by
  apply NatTrans.ext
  intro j
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    whiskerLeft_app, Category.comp_id, Category.id_comp]
  rfl

variable
  (hExact : ∀ j, (ShortComplex.mk ((ι.app j).f 0) ((I.obj j).d 0 1)
    (by rw [(ι.app j).comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
  (hMono : ∀ j, Mono ((ι.app j).f 0))
  (hKernel : ∀ j, PreservesLimit (parallelPair ((I.obj j).d 0 1) 0) F)

/-- Pointwise exactness, source monicity and selected-kernel preservation give an H0 NatIso.
Its naturality is inherited from the actual coaugmentation diagram, rather than an output input. -/
def mappedCoaugmentationH0NatIso :
    X ⋙ F ≅ I ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0 :=
  NatIso.ofComponents
    (fun j => by
      let _ := hKernel j
      exact F.mappedCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j))
    (by
      intro i j f
      change F.map (X.map f) ≫ F.mappedCoaugmentationClassMap (I.obj j) (ι.app j) =
        F.mappedCoaugmentationClassMap (I.obj i) (ι.app i) ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (I.map f)) 0
      exact (F.mappedCoaugmentationH0NatTrans X I ι).naturality f)

/-- The forward natural H0 isomorphism is its original raw coaugmentation class map. -/
theorem mappedCoaugmentationH0NatIso_hom :
    (F.mappedCoaugmentationH0NatIso X I ι hExact hMono hKernel).hom =
      F.mappedCoaugmentationH0NatTrans X I ι := by
  apply NatTrans.ext
  intro j
  rfl

/-- A map of coaugmentation diagrams transports their natural H0 classes by its actual square. -/
theorem mappedCoaugmentationH0NatTrans_naturality
    (Y : J ⥤ C) (K : J ⥤ CochainComplex C ℕ)
    (κ : Y ⋙ CochainComplex.single₀ C ⟶ K)
    (f : X ⟶ Y) (g : I ⟶ K)
    (h : whiskerRight f (CochainComplex.single₀ C) ≫ κ = ι ≫ g) :
    whiskerRight f F ≫ F.mappedCoaugmentationH0NatTrans Y K κ =
      F.mappedCoaugmentationH0NatTrans X I ι ≫
        whiskerRight g (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0) := by
  apply NatTrans.ext
  intro j
  change F.map (f.app j) ≫ F.mappedCoaugmentationClassMap (K.obj j) (κ.app j) =
    F.mappedCoaugmentationClassMap (I.obj j) (ι.app j) ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (g.app j)) 0
  apply F.mappedCoaugmentationClassMap_naturality
  have hc := congrArg (fun a : X ⋙ CochainComplex.single₀ C ⟶ K => a.app j) h
  have hz := HomologicalComplex.congr_hom hc 0
  simpa only [NatTrans.comp_app, whiskerRight_app, HomologicalComplex.comp_f,
    CochainComplex.single₀_map_f_zero] using hz.symm

end Diagrams

section Reindex

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  (T : K ⥤ J) (X : J ⥤ C) (I : J ⥤ CochainComplex C ℕ)
  (ι : X ⋙ CochainComplex.single₀ C ⟶ I)

/-- Reindex the input coaugmentation diagram with the actual functor associator. -/
def reindexCoaugmentation : (T ⋙ X) ⋙ CochainComplex.single₀ C ⟶ T ⋙ I :=
  (Functor.associator T X (CochainComplex.single₀ C)).hom ≫ whiskerLeft T ι

/-- Reindexing the input diagram preserves its actual component coaugmentation. -/
@[simp]
theorem reindexCoaugmentation_app (k : K) :
    (reindexCoaugmentation T X I ι).app k = ι.app (T.obj k) := by
  simp only [reindexCoaugmentation, NatTrans.comp_app, Functor.associator_hom_app,
    whiskerLeft_app, Category.id_comp]

/-- The H0 class construction commutes with arbitrary reindexing and the native associators. -/
theorem mappedCoaugmentationH0NatTrans_reindex :
    (Functor.associator T X F).hom ≫
        whiskerLeft T (F.mappedCoaugmentationH0NatTrans X I ι) =
      F.mappedCoaugmentationH0NatTrans (T ⋙ X) (T ⋙ I)
          (reindexCoaugmentation T X I ι) ≫
        (Functor.associator T I
          (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)).hom := by
  apply NatTrans.ext
  intro k
  simp only [NatTrans.comp_app, Functor.associator_hom_app, whiskerLeft_app,
    Category.id_comp, Category.comp_id]
  change F.mappedCoaugmentationClassMap (I.obj (T.obj k)) (ι.app (T.obj k)) =
    F.mappedCoaugmentationClassMap (I.obj (T.obj k))
      ((reindexCoaugmentation T X I ι).app k)
  rw [reindexCoaugmentation_app]

end Reindex

end CategoryTheory.Functor
