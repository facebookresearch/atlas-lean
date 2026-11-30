/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.CoaugmentationH0CoefficientComparison

/-!
# Coefficient changes on coaugmentation diagrams

The native coefficient cochain transformation gives natural cycle and H0 maps on any
coaugmentation diagram. The actual coaugmentation squares, coefficient components and
reindexing associators commute. Only the H0 isomorphism statements use pointwise source
exactness, source monicity and preservation of the selected kernels.
-/

@[expose] public section
noncomputable section
universe u v u' v' uJ vJ uK vK
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (γ : F ⟶ G) {J : Type uJ} [Category.{vJ} J]
  (X : J ⥤ C) (I : J ⥤ CochainComplex C ℕ)
  (ι : X ⋙ CochainComplex.single₀ C ⟶ I)

/-- Coefficient changes commute with the actual cycle family of an arbitrary diagram. -/
theorem mappedCoaugmentationCyclesNatTrans_naturality :
    whiskerRight X γ ≫ G.mappedCoaugmentationCyclesNatTrans X I ι =
      F.mappedCoaugmentationCyclesNatTrans X I ι ≫
        whiskerLeft I (whiskerRight (γ.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.cyclesFunctor D (ComplexShape.up ℕ) 0)) := by
  apply NatTrans.ext
  intro j
  change γ.app (X.obj j) ≫ G.mappedCoaugmentationCycle (I.obj j) (ι.app j) =
    F.mappedCoaugmentationCycle (I.obj j) (ι.app j) ≫
      HomologicalComplex.cyclesMap
        ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app (I.obj j)) 0
  exact γ.mappedCoaugmentationCycle_naturality (I.obj j) (ι.app j)

/-- The raw H0 class family is natural in the additive coefficient functor. -/
theorem mappedCoaugmentationH0NatTrans_naturality :
    whiskerRight X γ ≫ G.mappedCoaugmentationH0NatTrans X I ι =
      F.mappedCoaugmentationH0NatTrans X I ι ≫
        whiskerLeft I (whiskerRight (γ.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)) := by
  apply NatTrans.ext
  intro j
  change γ.app (X.obj j) ≫ G.mappedCoaugmentationClassMap (I.obj j) (ι.app j) =
    F.mappedCoaugmentationClassMap (I.obj j) (ι.app j) ≫
      HomologicalComplex.homologyMap
        ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app (I.obj j)) 0
  exact γ.mappedCoaugmentationClassMap_naturality (I.obj j) (ι.app j)

/-- Coefficient change and an actual map of coaugmentation diagrams commute on H0 classes. -/
theorem mappedCoaugmentationH0NatTrans_interchange
    (Y : J ⥤ C) (K : J ⥤ CochainComplex C ℕ)
    (κ : Y ⋙ CochainComplex.single₀ C ⟶ K)
    (f : X ⟶ Y) (g : I ⟶ K)
    (h : whiskerRight f (CochainComplex.single₀ C) ≫ κ = ι ≫ g) :
    whiskerRight f F ≫ F.mappedCoaugmentationH0NatTrans Y K κ ≫
        whiskerLeft K (whiskerRight (γ.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)) =
      whiskerRight X γ ≫ G.mappedCoaugmentationH0NatTrans X I ι ≫
        whiskerRight g (G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0) := by
  rw [← Category.assoc,
    F.mappedCoaugmentationH0NatTrans_naturality X I ι Y K κ f g h,
    Category.assoc]
  apply NatTrans.ext
  intro j
  change F.mappedCoaugmentationClassMap (I.obj j) (ι.app j) ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (g.app j)) 0 ≫
      HomologicalComplex.homologyMap
        ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app (K.obj j)) 0 =
    γ.app (X.obj j) ≫ G.mappedCoaugmentationClassMap (I.obj j) (ι.app j) ≫
      HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map (g.app j)) 0
  exact γ.mappedCoaugmentationClassMap_interchange (I.obj j) (ι.app j) (K.obj j) (g.app j)

/-- Sequential coefficient transformations retain their component composition on a diagram. -/
theorem mappedCoaugmentationH0NatTrans_comp {H : C ⥤ D} [H.Additive] (δ : G ⟶ H) :
    F.mappedCoaugmentationH0NatTrans X I ι ≫
        whiskerLeft I (whiskerRight ((γ ≫ δ).mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)) =
      (whiskerRight X γ ≫ whiskerRight X δ) ≫ H.mappedCoaugmentationH0NatTrans X I ι := by
  apply NatTrans.ext
  intro j
  change F.mappedCoaugmentationClassMap (I.obj j) (ι.app j) ≫
      HomologicalComplex.homologyMap
        (((γ ≫ δ).mapHomologicalComplex (ComplexShape.up ℕ)).app (I.obj j)) 0 =
    (γ.app (X.obj j) ≫ δ.app (X.obj j)) ≫
      H.mappedCoaugmentationClassMap (I.obj j) (ι.app j)
  exact γ.mappedCoaugmentationClassMap_comp (I.obj j) (ι.app j) δ

variable
  (hExact : ∀ j, (ShortComplex.mk ((ι.app j).f 0) ((I.obj j).d 0 1)
    (by rw [(ι.app j).comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
  (hMono : ∀ j, Mono ((ι.app j).f 0))
  (hKernelF : ∀ j, PreservesLimit (parallelPair ((I.obj j).d 0 1) 0) F)
  (hKernelG : ∀ j, PreservesLimit (parallelPair ((I.obj j).d 0 1) 0) G)

/-- The pointwise selected-kernel H0 natural isomorphisms commute with arbitrary coefficients. -/
theorem mappedCoaugmentationH0NatIso_naturality :
    whiskerRight X γ ≫ (G.mappedCoaugmentationH0NatIso X I ι hExact hMono hKernelG).hom =
      (F.mappedCoaugmentationH0NatIso X I ι hExact hMono hKernelF).hom ≫
        whiskerLeft I (whiskerRight (γ.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)) := by
  rw [Functor.mappedCoaugmentationH0NatIso_hom, Functor.mappedCoaugmentationH0NatIso_hom]
  exact γ.mappedCoaugmentationH0NatTrans_naturality X I ι

/-- Decoded coefficient naturality uses precisely the pointwise selected kernels. -/
theorem mappedCoaugmentationH0NatIso_inv_naturality :
    (F.mappedCoaugmentationH0NatIso X I ι hExact hMono hKernelF).inv ≫ whiskerRight X γ =
      whiskerLeft I (whiskerRight (γ.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)) ≫
        (G.mappedCoaugmentationH0NatIso X I ι hExact hMono hKernelG).inv := by
  apply NatTrans.ext
  intro j
  let _ := hKernelF j
  let _ := hKernelG j
  change (F.mappedCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j)).inv ≫
    γ.app (X.obj j) = HomologicalComplex.homologyMap
      ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app (I.obj j)) 0 ≫
    (G.mappedCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j)).inv
  exact (γ.mappedCoaugmentationH0Iso_inv_naturality (I.obj j) (ι.app j)
    (hExact j) (hMono j)).symm

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
  {J : Type uJ} [Category.{vJ} J]
  (X : J ⥤ C) (I : J ⥤ CochainComplex C ℕ)
  (ι : X ⋙ CochainComplex.single₀ C ⟶ I)
  (hExact : ∀ j, (ShortComplex.mk ((ι.app j).f 0) ((I.obj j).d 0 1)
    (by rw [(ι.app j).comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact)
  (hMono : ∀ j, Mono ((ι.app j).f 0))
  (hKernel : ∀ j, PreservesLimit (parallelPair ((I.obj j).d 0 1) 0) F)

/-- A structural coefficient NatIso transports each chosen kernel before forming the H0 NatIso. -/
def coefficientCoaugmentationH0NatIso :
    X ⋙ F ≅ I ⋙ G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0 :=
  NatIso.ofComponents
    (fun j => by
      let _ := hKernel j
      exact e.coefficientCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j))
    (by
      intro i j f
      let _ := hKernel i
      let _ := hKernel j
      change F.map (X.map f) ≫
          (e.coefficientCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j)).hom =
        (e.coefficientCoaugmentationH0Iso (I.obj i) (ι.app i) (hExact i) (hMono i)).hom ≫
          HomologicalComplex.homologyMap
            ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map (I.map f)) 0
      apply e.coefficientCoaugmentationH0Iso_naturality (I.obj i) (ι.app i)
        (hExact i) (hMono i) (I.obj j) (ι.app j) (hExact j) (hMono j) (X.map f) (I.map f)
      have h := HomologicalComplex.congr_hom (ι.naturality f) 0
      simpa only [Functor.comp_map, HomologicalComplex.comp_f,
        CochainComplex.single₀_map_f_zero] using h.symm)

/-- The mixed natural isomorphism retains the coefficient component and original class family. -/
theorem coefficientCoaugmentationH0NatIso_hom :
    (e.coefficientCoaugmentationH0NatIso X I ι hExact hMono hKernel).hom =
      whiskerRight X e.hom ≫ G.mappedCoaugmentationH0NatTrans X I ι := by
  apply NatTrans.ext
  intro j
  rfl

/-- The mixed diagram comparison is native coefficient transport after the original H0 Iso. -/
theorem coefficientCoaugmentationH0NatIso_eq_native :
    e.coefficientCoaugmentationH0NatIso X I ι hExact hMono hKernel =
      F.mappedCoaugmentationH0NatIso X I ι hExact hMono hKernel ≪≫
        isoWhiskerLeft I (isoWhiskerRight (e.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)) := by
  apply Iso.ext
  apply NatTrans.ext
  intro j
  let _ := hKernel j
  change (e.coefficientCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j)).hom =
    (F.mappedCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j)).hom ≫
      HomologicalComplex.homologyMap
        ((e.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app (I.obj j)) 0
  exact congrArg Iso.hom
    (e.coefficientCoaugmentationH0Iso_eq_native (I.obj j) (ι.app j) (hExact j) (hMono j))

/-- Structural coefficient composition agrees with native homology transport of diagrams. -/
theorem coefficientCoaugmentationH0NatIso_comp {H : C ⥤ D} [H.Additive] (e' : G ≅ H) :
    (e ≪≫ e').coefficientCoaugmentationH0NatIso X I ι hExact hMono hKernel =
      e.coefficientCoaugmentationH0NatIso X I ι hExact hMono hKernel ≪≫
        isoWhiskerLeft I (isoWhiskerRight (e'.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)) := by
  apply Iso.ext
  apply NatTrans.ext
  intro j
  let _ := hKernel j
  change ((e ≪≫ e').coefficientCoaugmentationH0Iso
      (I.obj j) (ι.app j) (hExact j) (hMono j)).hom =
    (e.coefficientCoaugmentationH0Iso (I.obj j) (ι.app j) (hExact j) (hMono j)).hom ≫
      HomologicalComplex.homologyMap
        ((e'.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app (I.obj j)) 0
  exact congrArg Iso.hom
    (e.coefficientCoaugmentationH0Iso_comp (I.obj j) (ι.app j) (hExact j) (hMono j) e')

end CategoryTheory.NatIso

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (γ : F ⟶ G)
  {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  (T : K ⥤ J) (X : J ⥤ C) (I : J ⥤ CochainComplex C ℕ)
  (ι : X ⋙ CochainComplex.single₀ C ⟶ I)

/-- Coefficient changes commute with reindexing the class family through native associators. -/
theorem mappedCoaugmentationH0NatTrans_reindex :
    (Functor.associator T X F).hom ≫
        whiskerLeft T (whiskerRight X γ ≫ G.mappedCoaugmentationH0NatTrans X I ι) =
      whiskerRight (T ⋙ X) γ ≫
        G.mappedCoaugmentationH0NatTrans (T ⋙ X) (T ⋙ I)
          (Functor.reindexCoaugmentation T X I ι) ≫
        (Functor.associator T I (G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)).hom := by
  apply NatTrans.ext
  intro k
  simp only [NatTrans.comp_app, Functor.associator_hom_app, whiskerLeft_app,
    whiskerRight_app, Category.id_comp, Category.comp_id]
  change γ.app (X.obj (T.obj k)) ≫
      G.mappedCoaugmentationClassMap (I.obj (T.obj k)) (ι.app (T.obj k)) =
    γ.app (X.obj (T.obj k)) ≫
      G.mappedCoaugmentationClassMap (I.obj (T.obj k))
        ((Functor.reindexCoaugmentation T X I ι).app k)
  rw [Functor.reindexCoaugmentation_app]

end CategoryTheory.NatTrans
