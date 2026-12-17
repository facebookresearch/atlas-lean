/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjectiveModel
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedModelHomologyNaturality
public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import MathlibExt.Algebra.Homology.Embedding.ExtendSingleNaturality
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Native R-plus on single complexes and ordinary right-derived objects

A native injective resolution gives an actual bounded K-injective
model by zero extension to integer degrees. Its original single
augmentation is a quasi-isomorphism by the native extension theorem.
The K-injective R-plus comparison, the existing mapped-extension
Iso and native homology of zero extension identify the same R-plus
homology with the ordinary right-derived object. No preservation of
homology by the coefficient functor is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CochainComplex.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The actual native single complex is a bounded plus object. -/
def singleZero (X : C) : CochainComplex.Plus C :=
  ⟨(HomologicalComplex.single C (.up ℤ) 0).obj X, 0, by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i (by omega)⟩

/-- The original native single maps form the functor on bounded single objects. -/
def singleZeroFunctor : C ⥤ CochainComplex.Plus C where
  obj X := singleZero X
  map f := ObjectProperty.homMk ((HomologicalComplex.single C (.up ℤ) 0).map f)
  map_id X := by
    apply (CochainComplex.Plus.ι C).map_injective
    exact (HomologicalComplex.single C (.up ℤ) 0).map_id X
  map_comp f g := by
    apply (CochainComplex.Plus.ι C).map_injective
    exact (HomologicalComplex.single C (.up ℤ) 0).map_comp f g

end CochainComplex.Plus

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] {X : C} (I : InjectiveResolution X)

/-- The original native resolution, zero extended to integer degrees, is a plus object. -/
def plusCocomplex : CochainComplex.Plus C :=
  ⟨I.cocomplex.extend ComplexShape.embeddingUpNat, 0, by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat i
      (by intro n; change (n : ℤ) ≠ i; omega)⟩

/-- The same zero extension has its actual original lower support. -/
theorem plusCocomplex_isStrictlyGE : I.plusCocomplex.obj.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat i
    (by intro n; change (n : ℤ) ≠ i; omega)

/-- Native injective terms and the actual support give K-injectivity of this same model. -/
theorem plusCocomplex_isKInjective : I.plusCocomplex.obj.IsKInjective := by
  letI : I.plusCocomplex.obj.IsStrictlyGE 0 := I.plusCocomplex_isStrictlyGE
  letI : ∀ i : ℤ, Injective (I.plusCocomplex.obj.X i) := by
    intro i
    change Injective ((I.cocomplex.extend ComplexShape.embeddingUpNat).X i)
    infer_instance
  exact CochainComplex.isKInjective_of_injective I.plusCocomplex.obj 0

/-- The native single-extension Iso retains the actual original resolution augmentation. -/
def plusι : CochainComplex.Plus.singleZero X ⟶ I.plusCocomplex :=
  ObjectProperty.homMk
    ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
      HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat)

/-- The actual native augmentation remains a quasi-isomorphism after zero extension. -/
theorem plusι_quasiIso : CochainComplex.Plus.quasiIso C I.plusι := by
  change QuasiIso
    ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
      HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat)
  infer_instance

variable {Y : C} (J : InjectiveResolution Y)

/-- The native zero-extension map is the same actual map of the plus models. -/
def plusMap (φ : I.cocomplex ⟶ J.cocomplex) : I.plusCocomplex ⟶ J.plusCocomplex :=
  ObjectProperty.homMk (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)

/-- An original resolution square retains the same integer-degree model augmentation square. -/
@[reassoc]
theorem plusι_naturality (f : X ⟶ Y) (φ : I.cocomplex ⟶ J.cocomplex)
    (h : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) :
    I.plusι ≫ I.plusMap J φ = (CochainComplex.Plus.singleZeroFunctor (C := C)).map f ≫ J.plusι := by
  apply (CochainComplex.Plus.ι C).map_injective
  change ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
      HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat) ≫
      HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat =
    (HomologicalComplex.single C (.up ℤ) 0).map f ≫
      ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Y 0 0 rfl).inv ≫
        HomologicalComplex.extendMap J.ι ComplexShape.embeddingUpNat)
  rw [Category.assoc, ← HomologicalComplex.extendMap_comp, h,
    HomologicalComplex.extendMap_comp, ← Category.assoc,
    ← HomologicalComplex.extendSingleIso_inv_naturality, Category.assoc]

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive]

/-- Native R-plus on the actual single complex is the ordinary right-derived object. -/
def rightDerivedFunctorPlusSingleModelIso (X : C) (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj
        (F.rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (CochainComplex.Plus.singleZero X))) ≅
      (F.rightDerived n).obj X := by
  letI : I.plusCocomplex.obj.IsKInjective := I.plusCocomplex_isKInjective
  exact F.rightDerivedFunctorPlusModelHomologyIso
      (CochainComplex.Plus.singleZero X) I.plusCocomplex I.plusι I.plusι_quasiIso (n : ℤ) ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) (n : ℤ)).mapIso
      (((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).app I.cocomplex).symm) ≪≫
    ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat rfl ≪≫
    (I.isoRightDerivedObj F n).symm

/-- The same original resolution map gives naturality of the native single comparison. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleModelIso_naturality {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          ((CochainComplex.Plus.singleZeroFunctor (C := C)).map f))) ≫
        (rightDerivedFunctorPlusSingleModelIso F Y J n).hom =
      (rightDerivedFunctorPlusSingleModelIso F X I n).hom ≫ (F.rightDerived n).map f := by
  letI : I.plusCocomplex.obj.IsKInjective := I.plusCocomplex_isKInjective
  letI : J.plusCocomplex.obj.IsKInjective := J.plusCocomplex_isKInjective
  let H := HomologicalComplex.homologyFunctor D (.up ℤ) (n : ℤ)
  let eI := rightDerivedFunctorPlusModelHomologyIso F
    (CochainComplex.Plus.singleZero X) I.plusCocomplex I.plusι I.plusι_quasiIso (n : ℤ)
  let eJ := rightDerivedFunctorPlusModelHomologyIso F
    (CochainComplex.Plus.singleZero Y) J.plusCocomplex J.plusι J.plusι_quasiIso (n : ℤ)
  let cI := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app I.cocomplex
  let cJ := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app J.cocomplex
  let dI := ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  let dJ := ((F.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  let zI := I.isoRightDerivedObj F n
  let zJ := J.isoRightDerivedObj F n
  let u := (F.mapHomologicalComplex (.up ℤ)).map
    (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)
  let v := HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ)
    ComplexShape.embeddingUpNat
  let t := homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ) n
  let r := (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      ((CochainComplex.Plus.singleZeroFunctor (C := C)).map f)))
  have h₁ : r ≫ eJ.hom = eI.hom ≫ H.map u :=
    rightDerivedFunctorPlusModelHomologyIso_naturality F
      (CochainComplex.Plus.singleZero X) (CochainComplex.Plus.singleZero Y)
      I.plusCocomplex J.plusCocomplex I.plusι J.plusι I.plusι_quasiIso J.plusι_quasiIso
      ((CochainComplex.Plus.singleZeroFunctor (C := C)).map f) (I.plusMap J φ)
      (I.plusι_naturality J f φ hφ) (n : ℤ)
  have h₂ : H.map u ≫ H.map cJ = H.map cI ≫ H.map v := by
    have h := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.naturality φ
    simpa only [Functor.map_comp] using congrArg H.map h
  have h₃ : H.map v ≫ dJ.hom = dI.hom ≫ t :=
    HomologicalComplex.extendHomologyIso_hom_naturality
      ((F.mapHomologicalComplex (.up ℕ)).map φ) ComplexShape.embeddingUpNat (j := n) rfl
  have h₀ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      congrArg (fun g => g.f 0) hφ
  have h₄ : t ≫ zJ.inv = zI.inv ≫ (F.rightDerived n).map f :=
    (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ h₀ F n).symm
  change r ≫ (eJ.hom ≫ H.map cJ ≫ dJ.hom ≫ zJ.inv) =
    (eI.hom ≫ H.map cI ≫ dI.hom ≫ zI.inv) ≫ (F.rightDerived n).map f
  calc
    _ = eI.hom ≫ (H.map u ≫ H.map cJ ≫ dJ.hom ≫ zJ.inv) := by
      rw [← Category.assoc, h₁, Category.assoc]
    _ = eI.hom ≫ (H.map cI ≫ H.map v ≫ dJ.hom ≫ zJ.inv) := by
      rw [← Category.assoc (H.map u) (H.map cJ) (dJ.hom ≫ zJ.inv), h₂]
      simp only [Category.assoc]
    _ = eI.hom ≫ (H.map cI ≫ dI.hom ≫ t ≫ zJ.inv) := by
      rw [← Category.assoc (H.map v) dJ.hom zJ.inv, h₃]
      simp only [Category.assoc]
    _ = eI.hom ≫ (H.map cI ≫ dI.hom ≫ zI.inv ≫ (F.rightDerived n).map f) := by rw [h₄]
    _ = _ := by simp only [Category.assoc]

/-- The actual native model of a single object has zero R-plus homology in negative degrees. -/
theorem isZero_rightDerivedFunctorPlus_single_negative (X : C) (n : ℤ) (hn : n < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (CochainComplex.Plus.singleZero X)))) := by
  let I := injectiveResolution X
  letI : I.plusCocomplex.obj.IsKInjective := I.plusCocomplex_isKInjective
  letI : I.plusCocomplex.obj.IsStrictlyGE 0 := I.plusCocomplex_isStrictlyGE
  have hzero : IsZero (((F.mapHomologicalComplex (.up ℤ)).obj I.plusCocomplex.obj).X n) := by
    have hge : ((F.mapHomologicalComplex (.up ℤ)).obj I.plusCocomplex.obj).IsStrictlyGE 0 :=
      inferInstance
    rw [CochainComplex.isStrictlyGE_iff] at hge
    exact hge n hn
  have hH := (HomologicalComplex.ExactAt.of_isZero hzero).isZero_homology
  exact hH.of_iso (rightDerivedFunctorPlusModelHomologyIso F
    (CochainComplex.Plus.singleZero X) I.plusCocomplex I.plusι I.plusι_quasiIso n)

end CategoryTheory.Functor
