/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.GrothendieckOriginalHyperReader
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Tactic

/-!
# Hyperderived homology of an original single object

The original injective-resolution augmentation identifies the native bounded-below
single object with the zero-extended identity-mapped resolution. Applying the native
hyperderived functor and the original resolution comparison computes its homology by
the ordinary right derived functor. Native shift comparisons compute single objects
in arbitrary cohomological degrees.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DerivedCategory.Plus

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

/-- The native degree-zero single complexes bundled in the bounded-below cochain category. -/
def singleCochainPlusFunctor : D ⥤ CochainComplex.Plus D :=
  (CochainComplex.plus D).lift (CochainComplex.singleFunctor D (0 : ℤ))
    (fun Y => ⟨0, inferInstance⟩)

/-- The original degree-zero single complex as a bounded-below cochain object. -/
def singleCochainPlus (Y : D) : CochainComplex.Plus D :=
  (singleCochainPlusFunctor (D := D)).obj Y

/-- The native localization comparison of the original degree-zero single object. -/
def singleQIso (Y : D) :
    (Q (C := D)).obj (singleCochainPlus Y) ≅ (singleFunctor D 0).obj Y :=
  ι.preimageIso ((QCompιIso D).app (singleCochainPlus Y) ≪≫
    ((singleFunctorιIso D 0).app Y).symm)

private theorem singleQIso_hom_naturality {Y Z : D} (f : Y ⟶ Z) :
    (Q (C := D)).map ((singleCochainPlusFunctor (D := D)).map f) ≫ (singleQIso Z).hom =
      (singleQIso Y).hom ≫ (singleFunctor D 0).map f := by
  apply ι.map_injective
  simp only [Functor.map_comp, singleQIso, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
  have hQ := (QCompιIso D).hom.naturality ((singleCochainPlusFunctor (D := D)).map f)
  have hS := (singleFunctorιIso D 0).inv.naturality f
  rw [← Category.assoc, hQ, Category.assoc, hS, Category.assoc]

private theorem singleQIso_inv_naturality {Y Z : D} (f : Y ⟶ Z) :
    (singleFunctor D 0).map f ≫ (singleQIso Z).inv =
      (singleQIso Y).inv ≫ (Q (C := D)).map
        ((singleCochainPlusFunctor (D := D)).map f) := by
  calc
    _ = (singleQIso Y).inv ≫ ((singleQIso Y).hom ≫ (singleFunctor D 0).map f) ≫
        (singleQIso Z).inv := by simp [Category.assoc]
    _ = (singleQIso Y).inv ≫
        ((Q (C := D)).map ((singleCochainPlusFunctor (D := D)).map f) ≫
          (singleQIso Z).hom) ≫ (singleQIso Z).inv := by
      rw [← singleQIso_hom_naturality f]
    _ = _ := by simp [Category.assoc]

variable [EnoughInjectives D]

/-- The original injective augmentation extended to the bounded-below single model. -/
def singleToMappedIdPlus {Y : D} (I : InjectiveResolution Y) :
    singleCochainPlus Y ⟶ InjectiveResolution.mappedCochainPlus (𝟭 D) I :=
  ObjectProperty.homMk
    ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Y
        (0 : ℕ) (0 : ℤ) rfl).inv ≫
      HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat ≫
      ((ComplexShape.embeddingUpNat.extendFunctor D).mapIso
        ((Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℕ)).app I.cocomplex)).inv)

private theorem singleToMappedIdPlus_quasiIso {Y : D} (I : InjectiveResolution Y) :
    QuasiIso (singleToMappedIdPlus I).hom := by
  dsimp [singleToMappedIdPlus]
  infer_instance

private theorem singleToMappedIdPlus_f_zero {Y : D} (I : InjectiveResolution Y) :
    (singleToMappedIdPlus I).hom.f 0 ≫
        ((((𝟭 D).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat (by rfl)).hom = I.ι.f 0 := by
  simp [singleToMappedIdPlus, ComplexShape.Embedding.extendFunctor,
    HomologicalComplex.extendSingleIso_inv_f,
    HomologicalComplex.extendMap_f I.ι ComplexShape.embeddingUpNat (by rfl),
    HomologicalComplex.extendMap_f
      ((Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℕ)).inv.app I.cocomplex)
      ComplexShape.embeddingUpNat (by rfl),
    Functor.mapHomologicalComplexIdIso, singleCochainPlus, singleCochainPlusFunctor,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq, Category.assoc]

private theorem singleToMappedIdPlus_naturality
    {Y Z : D} (f : Y ⟶ Z) (I : InjectiveResolution Y) (J : InjectiveResolution Z)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (singleCochainPlusFunctor (D := D)).map f ≫ singleToMappedIdPlus J =
      singleToMappedIdPlus I ≫ InjectiveResolution.mappedCochainPlusMap (𝟭 D) I J φ := by
  apply (CochainComplex.Plus.ι D).map_injective
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_mono
    ((((𝟭 D).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).extendXIso
      ComplexShape.embeddingUpNat (by rfl)).hom).1
  change ((CochainComplex.singleFunctor D (0 : ℤ)).map f).f 0 ≫
      (singleToMappedIdPlus J).hom.f 0 ≫ _ =
    (singleToMappedIdPlus I).hom.f 0 ≫
      (HomologicalComplex.extendMap
        (((𝟭 D).mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
        ComplexShape.embeddingUpNat).f 0 ≫ _
  rw [singleToMappedIdPlus_f_zero J,
    HomologicalComplex.extendMap_f
      (((𝟭 D).mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
      ComplexShape.embeddingUpNat (by rfl)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, singleToMappedIdPlus_f_zero I]
  simpa [HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq] using hφ.symm

/-- The original single object identified with its localized mapped injective model. -/
def singleModelIso {Y : D} (I : InjectiveResolution Y) :
    (singleFunctor D 0).obj Y ≅
      (Q (C := D)).obj (InjectiveResolution.mappedCochainPlus (𝟭 D) I) := by
  let j := singleToMappedIdPlus I
  letI : QuasiIso j.hom := singleToMappedIdPlus_quasiIso I
  letI : IsIso ((Q (C := D)).map j) :=
    (CochainComplex.Plus.isIso_Q_map_iff_quasiIso j).2 inferInstance
  exact (singleQIso Y).symm ≪≫ asIso ((Q (C := D)).map j)

private theorem singleModelIso_hom_naturality
    {Y Z : D} (f : Y ⟶ Z) (I : InjectiveResolution Y) (J : InjectiveResolution Z)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (singleFunctor D 0).map f ≫ (singleModelIso J).hom =
      (singleModelIso I).hom ≫ (Q (C := D)).map
        (InjectiveResolution.mappedCochainPlusMap (𝟭 D) I J φ) := by
  have hj := congrArg (Q (C := D)).map (singleToMappedIdPlus_naturality f I J φ hφ)
  simp only [Functor.map_comp] at hj
  change (singleFunctor D 0).map f ≫ ((singleQIso Z).inv ≫ _) =
    ((singleQIso Y).inv ≫ _) ≫ _
  rw [← Category.assoc, singleQIso_inv_naturality f, Category.assoc, hj, Category.assoc]

private theorem singleModelIso_inv_naturality
    {Y Z : D} (f : Y ⟶ Z) (I : InjectiveResolution Y) (J : InjectiveResolution Z)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (Q (C := D)).map (InjectiveResolution.mappedCochainPlusMap (𝟭 D) I J φ) ≫
        (singleModelIso J).inv = (singleModelIso I).inv ≫ (singleFunctor D 0).map f := by
  calc
    _ = (singleModelIso I).inv ≫
        ((singleModelIso I).hom ≫ (Q (C := D)).map
          (InjectiveResolution.mappedCochainPlusMap (𝟭 D) I J φ)) ≫
        (singleModelIso J).inv := by simp [Category.assoc]
    _ = (singleModelIso I).inv ≫
        ((singleFunctor D 0).map f ≫ (singleModelIso J).hom) ≫
        (singleModelIso J).inv := by rw [← singleModelIso_hom_naturality f I J φ hφ]
    _ = _ := by simp [Category.assoc]

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- The original native hyperderived single-object model computes ordinary right
derivation through its original injective-resolution augmentation. -/
def singleHyperderivedHomologyIso (Y : D) (I : InjectiveResolution Y) (p : ℕ) :
    (DerivedCategory.Plus.homologyFunctor E (p : ℤ)).obj
        (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor D 0).obj Y)) ≅
      (G.rightDerived p).obj Y := by
  have hA : ∀ (Z : D) [Injective Z] (n : ℕ),
      IsZero ((G.rightDerived (n + 1)).obj ((𝟭 D).obj Z)) := by
    intro Z hZ n
    exact G.isZero_rightDerived_obj_injective_succ n Z
  exact (DerivedCategory.Plus.homologyFunctor E (p : ℤ)).mapIso
      (G.rightDerivedFunctorPlus.mapIso (DerivedCategory.Plus.singleModelIso I)) ≪≫
    InjectiveResolution.originalHyperderivedCompositeIso (𝟭 D) G hA I p ≪≫
    ((Functor.leftUnitor G).rightDerived p).app Y

/-- The original hyperderived single-object reader commutes with an actual
augmented injective-resolution lift. -/
theorem singleHyperderivedHomologyIso_inv_naturality
    {Y Z : D} (f : Y ⟶ Z) (I : InjectiveResolution Y) (J : InjectiveResolution Z)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (p : ℕ) :
    (G.rightDerived p).map f ≫ (singleHyperderivedHomologyIso G Z J p).inv =
      (singleHyperderivedHomologyIso G Y I p).inv ≫
        (DerivedCategory.Plus.homologyFunctor E (p : ℤ)).map
          (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor D 0).map f)) := by
  let H := DerivedCategory.Plus.homologyFunctor E (p : ℤ)
  let e := (Functor.leftUnitor G).rightDerived p
  have hA : ∀ (W : D) [Injective W] (n : ℕ),
      IsZero ((G.rightDerived (n + 1)).obj ((𝟭 D).obj W)) := by
    intro W hW n
    exact G.isZero_rightDerived_obj_injective_succ n W
  let aI := InjectiveResolution.originalHyperderivedCompositeIso (𝟭 D) G hA I p
  let aJ := InjectiveResolution.originalHyperderivedCompositeIso (𝟭 D) G hA J p
  let mI := DerivedCategory.Plus.singleModelIso I
  let mJ := DerivedCategory.Plus.singleModelIso J
  have hI : (singleHyperderivedHomologyIso G Y I p).inv =
      e.inv.app Y ≫ aI.inv ≫ H.map (G.rightDerivedFunctorPlus.map mI.inv) := by
    simp [singleHyperderivedHomologyIso, e, aI, H, Category.assoc]
  have hJ : (singleHyperderivedHomologyIso G Z J p).inv =
      e.inv.app Z ≫ aJ.inv ≫ H.map (G.rightDerivedFunctorPlus.map mJ.inv) := by
    simp [singleHyperderivedHomologyIso, e, aJ, H, Category.assoc]
  have h₀ := e.inv.naturality f
  have h₁ := InjectiveResolution.originalHyperderivedCompositeIso_inv_naturality
    (𝟭 D) G hA f I J φ hφ p
  have h₂ := congrArg (fun v => H.map (G.rightDerivedFunctorPlus.map v))
    (DerivedCategory.Plus.singleModelIso_inv_naturality f I J φ hφ)
  simp only [Functor.map_comp] at h₂
  rw [hI, hJ]
  calc
    _ = ((G.rightDerived p).map f ≫ e.inv.app Z) ≫ aJ.inv ≫
        H.map (G.rightDerivedFunctorPlus.map mJ.inv) := by simp only [Category.assoc]
    _ = (e.inv.app Y ≫ ((𝟭 D ⋙ G).rightDerived p).map f) ≫ aJ.inv ≫
        H.map (G.rightDerivedFunctorPlus.map mJ.inv) := by rw [h₀]
    _ = e.inv.app Y ≫ (aI.inv ≫ H.map (G.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.Q (C := D)).map
          (InjectiveResolution.mappedCochainPlusMap (𝟭 D) I J φ)))) ≫
        H.map (G.rightDerivedFunctorPlus.map mJ.inv) := by
      simpa only [Category.assoc] using congrArg
        (fun v => e.inv.app Y ≫ v ≫ H.map (G.rightDerivedFunctorPlus.map mJ.inv)) h₁
    _ = (e.inv.app Y ≫ aI.inv) ≫
        (H.map (G.rightDerivedFunctorPlus.map mI.inv) ≫
          H.map (G.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.singleFunctor D 0).map f))) := by
      simpa only [Category.assoc] using congrArg (fun v => (e.inv.app Y ≫ aI.inv) ≫ v) h₂
    _ = _ := by simp only [Category.assoc]

theorem singleHyperderivedHomologyIso_hom_naturality
    {Y Z : D} (f : Y ⟶ Z) (I : InjectiveResolution Y) (J : InjectiveResolution Z)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (p : ℕ) :
    (DerivedCategory.Plus.homologyFunctor E (p : ℤ)).map
        (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor D 0).map f)) ≫
        (singleHyperderivedHomologyIso G Z J p).hom =
      (singleHyperderivedHomologyIso G Y I p).hom ≫ (G.rightDerived p).map f := by
  have h := singleHyperderivedHomologyIso_inv_naturality G f I J φ hφ p
  calc
    _ = (singleHyperderivedHomologyIso G Y I p).hom ≫
        ((singleHyperderivedHomologyIso G Y I p).inv ≫
          (DerivedCategory.Plus.homologyFunctor E (p : ℤ)).map
            (G.rightDerivedFunctorPlus.map
              ((DerivedCategory.Plus.singleFunctor D 0).map f))) ≫
        (singleHyperderivedHomologyIso G Z J p).hom := by simp [Category.assoc]
    _ = (singleHyperderivedHomologyIso G Y I p).hom ≫
        ((G.rightDerived p).map f ≫ (singleHyperderivedHomologyIso G Z J p).inv) ≫
        (singleHyperderivedHomologyIso G Z J p).hom := by rw [← h]
    _ = _ := by simp [Category.assoc]

/-- Native single-functor and derived shift comparisons remove the original
cohomological single degree from the total homology degree. -/
def shiftedSingleHyperderivedHomologyIso (Y : D) (p q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E (p + q)).obj
        (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor D q).obj Y)) ≅
      (DerivedCategory.Plus.homologyFunctor E p).obj
        (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor D 0).obj Y)) := by
  let T := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let S := DerivedCategory.Plus.singleFunctors D
  let e := ((S.shiftIso (-q) q 0 (neg_add_cancel q)).app Y).symm
  exact (DerivedCategory.homologyFunctor E (p + q)).mapIso
      (T.mapIso e ≪≫ (T.commShiftIso (-q)).app ((S.functor 0).obj Y)) ≪≫
    (((DerivedCategory.homologyFunctor E 0).shiftIso (-q) (p + q) p (by omega)).app
      (T.obj ((S.functor 0).obj Y)))

/-- The original shifted-single comparison preserves actual coefficient maps. -/
theorem shiftedSingleHyperderivedHomologyIso_hom_naturality
    {Y Z : D} (f : Y ⟶ Z) (p q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E (p + q)).map
        (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor D q).map f)) ≫
        (shiftedSingleHyperderivedHomologyIso G Z p q).hom =
      (shiftedSingleHyperderivedHomologyIso G Y p q).hom ≫
        (DerivedCategory.Plus.homologyFunctor E p).map
          (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor D 0).map f)) := by
  let T := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let S := DerivedCategory.Plus.singleFunctors D
  let H := DerivedCategory.homologyFunctor E (p + q)
  let e := (S.shiftIso (-q) q 0 (neg_add_cancel q)).symm
  let c := T.commShiftIso (-q)
  let a := (DerivedCategory.homologyFunctor E 0).shiftIso (-q) (p + q) p (by omega)
  have h₁ := congrArg (fun v => H.map (T.map v)) (e.hom.naturality f)
  have h₂ := congrArg H.map (c.hom.naturality ((S.functor 0).map f))
  have h₃ := a.hom.naturality (T.map ((S.functor 0).map f))
  simp only [Functor.map_comp] at h₁ h₂
  simp only [shiftedSingleHyperderivedHomologyIso, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp]
  change H.map (T.map ((S.functor q).map f)) ≫
      (H.map (T.map (e.hom.app Z)) ≫ H.map (c.hom.app ((S.functor 0).obj Z)) ≫
        a.hom.app (T.obj ((S.functor 0).obj Z))) =
    (H.map (T.map (e.hom.app Y)) ≫ H.map (c.hom.app ((S.functor 0).obj Y)) ≫
      a.hom.app (T.obj ((S.functor 0).obj Y))) ≫
      (DerivedCategory.homologyFunctor E p).map (T.map ((S.functor 0).map f))
  let l := H.map (T.map ((S.functor q).map f))
  let uI := H.map (T.map (e.hom.app Y))
  let uJ := H.map (T.map (e.hom.app Z))
  let vI := H.map (c.hom.app ((S.functor 0).obj Y))
  let vJ := H.map (c.hom.app ((S.functor 0).obj Z))
  let aI := a.hom.app (T.obj ((S.functor 0).obj Y))
  let aJ := a.hom.app (T.obj ((S.functor 0).obj Z))
  let b := H.map (T.map (((S.functor 0).map f)⟦-q⟧'))
  let d := H.map ((T.map ((S.functor 0).map f))⟦-q⟧')
  let r := (DerivedCategory.homologyFunctor E p).map (T.map ((S.functor 0).map f))
  change l ≫ uJ = uI ≫ b at h₁
  change b ≫ vJ = vI ≫ d at h₂
  change d ≫ aJ = aI ≫ r at h₃
  change l ≫ (uJ ≫ vJ ≫ aJ) = (uI ≫ vI ≫ aI) ≫ r
  calc
    _ = (l ≫ uJ) ≫ vJ ≫ aJ := by simp only [Category.assoc]
    _ = (uI ≫ b) ≫ vJ ≫ aJ := by rw [h₁]
    _ = uI ≫ (vI ≫ d) ≫ aJ := by
      simpa only [Category.assoc] using congrArg (fun m => uI ≫ m ≫ aJ) h₂
    _ = (uI ≫ vI) ≫ (aI ≫ r) := by
      simpa only [Category.assoc] using congrArg (fun m => (uI ≫ vI) ≫ m) h₃
    _ = _ := by simp only [Category.assoc]

/-- Hyperderived cohomology of the original degree-`q` single computes `RᵖG`. -/
def shiftedSingleRightDerivedIso (Y : D) (I : InjectiveResolution Y) (p : ℕ) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + q)).obj
        (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor D q).obj Y)) ≅
      (G.rightDerived p).obj Y :=
  shiftedSingleHyperderivedHomologyIso G Y p q ≪≫ singleHyperderivedHomologyIso G Y I p

theorem shiftedSingleRightDerivedIso_hom_naturality
    {Y Z : D} (f : Y ⟶ Z) (I : InjectiveResolution Y) (J : InjectiveResolution Z)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0)
    (p : ℕ) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + q)).map
        (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor D q).map f)) ≫
        (shiftedSingleRightDerivedIso G Z J p q).hom =
      (shiftedSingleRightDerivedIso G Y I p q).hom ≫ (G.rightDerived p).map f := by
  change _ ≫ ((shiftedSingleHyperderivedHomologyIso G Z p q).hom ≫
      (singleHyperderivedHomologyIso G Z J p).hom) =
    ((shiftedSingleHyperderivedHomologyIso G Y p q).hom ≫
      (singleHyperderivedHomologyIso G Y I p).hom) ≫ _
  rw [← Category.assoc, shiftedSingleHyperderivedHomologyIso_hom_naturality,
    Category.assoc, singleHyperderivedHomologyIso_hom_naturality G f I J φ hφ p,
    Category.assoc]

end CategoryTheory.Functor
