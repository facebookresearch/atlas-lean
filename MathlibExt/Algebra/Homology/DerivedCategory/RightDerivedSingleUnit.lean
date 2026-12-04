/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
StacksFrontier/Homology/DerivedIndexing/StandardComparison.lean
StacksFrontier/Homology/DerivedIndexing/StandardComparisonUnit.lean
StacksFrontier/Homology/DerivedIndexing/SingleDegreeUnit.lean
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/
ConnectingMorphism/ExtendedHomologyDelta.lean
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/
ConnectingMorphism/MappingConePlusDelta.lean
https://github.com/AxiomMath/Stacks
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
License: Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The source files carry no author or copyright lines.
Modifications: generic injective-resolution and singleton-unit comparison
components use the present helper chain and integer-degree transports;
no source package is imported.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleComparison
import all Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Compatibility of singleton comparisons with the derived unit

The comparison with ordinary right-derived functors is computed on the
extended injective resolution. Its degree-zero component carries the
coefficient-normalized derived unit to the canonical ordinary derived unit.
The proof identifies their cycle lifts and homology projections before
canceling the comparison isomorphisms.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe v v' u u' w w'


/- Private same-module normalization support, adapted from the exact public
AxiomMath/Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb generic comparison block.
This fragment must be appended within the Single module so the existing private
chosen-resolution comparison helpers retain their original encoding. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits ComplexShape

private noncomputable def mapExtendIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {I I' : Type*} {c : ComplexShape I} {c' : ComplexShape I'}
    (F : A ⥤ B) [F.Additive] (e : c.Embedding c') (K : HomologicalComplex A c) :=
  (F.mapHomologicalComplexExtendIso e).app K

private noncomputable def derivedMapExtendIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {I I' : Type*} {c : ComplexShape I} {c' : ComplexShape I'}
    (F : A ⥤ B) [F.Additive] (e : c.Embedding c') (K : HomologicalComplex A c) :=
  (mapExtendIso F e K).symm

private noncomputable def homologyFunctorObjIso
    {B : Type*} [Category* B] [Abelian B] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex B c) (i : ι) :
    (HomologicalComplex.homologyFunctor B c i).obj K ≅ K.homology i :=
  Iso.refl _

private noncomputable def extendedHomologyTailIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] (K : CochainComplex A ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj
        (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  HomologicalComplex.homologyMapIso
      (derivedMapExtendIso F ComplexShape.embeddingUpNat K) (n : ℤ) ≪≫
    (((F.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) (by simp))

private noncomputable def extendedHomologyIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    (K : CochainComplex A ℕ) (n : ℕ) :
    (DerivedCategory.homologyFunctor B (n : ℤ)).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient B (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj
            (K.extend ComplexShape.embeddingUpNat)))) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (DerivedCategory.homologyFunctor B (n : ℤ)).mapIso
      ((DerivedCategory.quotientCompQhIso B).app ((F.mapHomologicalComplex _).obj
        (K.extend ComplexShape.embeddingUpNat))) ≪≫
    ((DerivedCategory.homologyFunctorFactors B (n : ℤ)).app
      ((F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat))) ≪≫
    homologyFunctorObjIso
      ((F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat))
      (n : ℤ) ≪≫
    extendedHomologyTailIso F K n

private noncomputable def singleCochainPlusFunctor
    {A : Type*} [Category A] [Abelian A] : A ⥤ CochainComplex.Plus A where
  obj M := ⟨(CochainComplex.singleFunctor A 0).obj M, 0, inferInstance⟩
  map f := ⟨(CochainComplex.singleFunctor A 0).map f⟩
  map_id M := by ext; simp
  map_comp f g := by ext; simp

private noncomputable def singlePlusToCochainQuotientIso
    {A : Type*} [Category A] [Abelian A] :
    HomotopyCategory.Plus.singleFunctor A 0 ≅
      singleCochainPlusFunctor (A := A) ⋙ HomotopyCategory.Plus.quotient A := by
  apply Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι A)
  calc
    _ ≅ HomotopyCategory.singleFunctor A 0 :=
      HomotopyCategory.Plus.singleFunctorCompιIso A 0
    _ ≅ CochainComplex.singleFunctor A 0 ⋙
        HomotopyCategory.quotient A (ComplexShape.up ℤ) :=
      HomotopyCategory.singleFunctorPostcompQuotientIso A 0
    _ ≅ singleCochainPlusFunctor (A := A) ⋙
        HomotopyCategory.Plus.quotient A ⋙ HomotopyCategory.Plus.ι A :=
      Functor.isoWhiskerLeft (singleCochainPlusFunctor (A := A))
        (HomotopyCategory.Plus.quotientCompιIso A).symm

private noncomputable def resolutionCochainPlus
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    CochainComplex.Plus A :=
  ⟨I.cocomplex.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

private instance resolutionCochainPlus_injective
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) (j : ℤ) :
    Injective ((resolutionCochainPlus I).obj.X j) := by
  dsimp only [resolutionCochainPlus]
  infer_instance

private noncomputable def resolutionSingleHom
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    (CochainComplex.singleFunctor A 0).obj M ⟶
      I.cocomplex.extend ComplexShape.embeddingUpNat :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
    HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat

private instance resolutionSingleHom_quasiIso
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    QuasiIso (resolutionSingleHom I) := by
  dsimp only [resolutionSingleHom]
  infer_instance

private noncomputable def resolutionSinglePlusHom
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    (singleCochainPlusFunctor (A := A)).obj M ⟶ resolutionCochainPlus I :=
  ⟨resolutionSingleHom I⟩

private theorem resolutionSinglePlusHom_qh_isIso
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {M : A}
    (I : InjectiveResolution M) :
    IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) :=
  Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff (resolutionSingleHom I)).2
      (inferInstanceAs (QuasiIso (resolutionSingleHom I))))

private noncomputable def resolutionDerivedIso
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {M : A}
    (I : InjectiveResolution M) :
    (DerivedCategory.Plus.singleFunctor A 0).obj M ≅
      DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  (singleQhIso (C := A) 0).app M ≪≫
    Functor.mapIso DerivedCategory.Plus.Qh
      ((singlePlusToCochainQuotientIso (A := A)).app M) ≪≫
    @asIso _ _ _ _ (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)))
      (resolutionSinglePlusHom_qh_isIso I)

private noncomputable def derivedPlusResolutionHomologyIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {M : A} (I : InjectiveResolution M) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (n : ℤ))).obj M ≅
      (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).obj
        ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I))) :=
  (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).mapIso
    (F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm)

private noncomputable def derivedPlusToStandardObjOfResolution
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {M : A} (I : InjectiveResolution M) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (n : ℤ))).obj M ≅ (F.rightDerived n).obj M :=
  derivedPlusResolutionHomologyIso F I n ≪≫
    extendedHomologyIso F I.cocomplex n ≪≫ (I.isoRightDerivedObj F n).symm

private noncomputable def derivedPlusToStandardObj
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (M : A) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (n : ℤ))).obj M ≅ (F.rightDerived n).obj M :=
  derivedPlusToStandardObjOfResolution F (injectiveResolution M) n

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- This is the inverse coordinate law of the existing extension comparison.
It uses only the published forward coordinate law and the inverse identity. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
universe uC vC uD vD i j

private theorem mapExtendIso_inv_f_eq
    {ι : Type i} {ι' : Type j} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (e : c.Embedding c') (K : HomologicalComplex C c)
    (a : ι) (a' : ι') (h : e.f a = a') :
    ((F.mapHomologicalComplexExtendIso e).inv.app K).f a' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom =
      F.map (K.extendXIso e h).hom := by
  let E := (F.mapHomologicalComplexExtendIso e).app K
  have hf := F.mapHomologicalComplexExtendIso_hom_app_f e K a a' h
  have hi : E.inv.f a' ≫ E.hom.f a' = 𝟙 _ := by
    have hx := congrArg (fun f :
        ((e.extendFunctor C ⋙ F.mapHomologicalComplex c').obj K) ⟶
          ((e.extendFunctor C ⋙ F.mapHomologicalComplex c').obj K) => f.f a')
      E.inv_hom_id
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using hx
  exact (congrArg (fun z => E.inv.f a' ≫ z) hf.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ F.map (K.extendXIso e h).hom) hi).trans
        (Category.id_comp _)))

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Private source-written comparison normal forms. Adapted from AxiomMath/Stacks
commit ea58435651f8d008abd1b5ec5e534e75a56957bb, Apache-2.0.
Same-module draft; Native and acceptance remain pending. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]

private lemma ι_map_singleIsoResPlusQh_hom_app (X : C) :
    DerivedCategory.Plus.ι.map ((singleIsoResPlusQh (C := C)).hom.app X) =
      (DerivedCategory.Plus.singleFunctorιIso C 0 ≪≫
        DerivedCategory.singleFunctorIsoCompQh C 0 ≪≫
        asIso (Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh) ≪≫
        (Functor.isoWhiskerRight (resPlusCompιIso (C := C)) DerivedCategory.Qh).symm ≪≫
        (Functor.isoWhiskerLeft resPlus
          (DerivedCategory.Plus.QhCompιIsoιCompQh C)).symm).hom.app X :=
  DerivedCategory.Plus.ι.map_preimage _

private lemma singleFunctorιIso_hom_app (X : C) :
    (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app X =
      𝟙 ((DerivedCategory.Plus.singleFunctor C 0 ⋙ DerivedCategory.Plus.ι).obj X) := rfl

private lemma resPlusCompιIso_inv_app (X : C) :
    (resPlusCompιIso (C := C)).inv.app X = 𝟙 (resH.obj X) := rfl

private lemma QhCompιIsoιCompQh_inv_app (K : HomotopyCategory.Plus C) :
    (DerivedCategory.Plus.QhCompιIsoιCompQh C).inv.app K =
      𝟙 ((HomotopyCategory.Plus.ι C ⋙ DerivedCategory.Qh).obj K) := rfl

private lemma head_id {X : Type*} [Category* X] {a b c : X} (q : a ⟶ b) (r : b ⟶ c)
    (i₁ : a ⟶ a) (i₂ i₃ : c ⟶ c) (h₁ : i₁ = 𝟙 a) (h₂ : i₂ = 𝟙 c) (h₃ : i₃ = 𝟙 c) :
    i₁ ≫ q ≫ r ≫ i₂ ≫ i₃ = q ≫ r := by
  subst h₁ h₂ h₃; simp

private lemma ι_map_singleIsoResPlusQh_hom_app_eq (X : C) :
    DerivedCategory.Plus.ι.map ((singleIsoResPlusQh (C := C)).hom.app X) =
      (DerivedCategory.singleFunctorIsoCompQh C 0).hom.app X ≫
        DerivedCategory.Qh.map (resUnit.app X) := by
  rw [ι_map_singleIsoResPlusQh_hom_app]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, asIso_hom,
    whiskerRight_app, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    whiskerLeft_app, singleFunctorιIso_hom_app, resPlusCompιIso_inv_app,
    QhCompιIsoιCompQh_inv_app]
  exact head_id _ _ _ _ _ rfl
    (CategoryTheory.Functor.map_id DerivedCategory.Qh (resH.obj X)) rfl

private lemma tail_ids {X : Type*} [Category* X] {a b c d : X} (q : a ⟶ b) (r : b ⟶ c)
    (p : c ⟶ d) (i₁ i₂ : d ⟶ d) (h₁ : i₁ = 𝟙 d) (h₂ : i₂ = 𝟙 d) :
    q ≫ r ≫ p ≫ i₁ ≫ i₂ = q ≫ r ≫ p := by subst h₁ h₂; simp

private lemma rightDerivedPlusIsoRes_hom_app (n : ℤ) (X : C) :
    (rightDerivedPlusIsoRes F n).hom.app X =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map ((singleIsoResPlusQh (C := C)).hom.app X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map ((resDerivedIso F).inv.app X) ≫
          (plusHomologyIso (D := D) n).hom.app
            (F.mapHomotopyCategoryPlus.obj (resPlus.obj X)) := by
  have h₄ : (mapPlusCompιIso F).hom.app (resPlus.obj X) = 𝟙 _ := rfl
  have h₅ : (resPlusCompιIso (C := C)).hom.app X = 𝟙 _ := rfl
  have h : (rightDerivedPlusIsoRes F n).hom.app X =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map ((singleIsoResPlusQh (C := C)).hom.app X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map ((resDerivedIso F).inv.app X) ≫
          (plusHomologyIso (D := D) n).hom.app
              (F.mapHomotopyCategoryPlus.obj (resPlus.obj X)) ≫
            (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map
                ((mapPlusCompιIso F).hom.app (resPlus.obj X)) ≫
              (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                  HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map
                ((resPlusCompιIso (C := C)).hom.app X) := rfl
  exact h.trans (tail_ids _ _ _ _ _
    ((congrArg (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map h₄).trans
      ((HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map_id _))
    ((congrArg (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map h₅).trans
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map_id _)))

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Exact generic reference proof blocks, adapted from ea584; Apache-2.0.
Private same-module draft. No new resolution engine or assumed comparison. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive]

private theorem map_fullyFaithfulCancelRight_hom_app {Ca Cb Cc : Type*}
    [Category* Ca] [Category* Cb]
    [Category* Cc] {Fa Ga : Ca ⥤ Cb} (H : Cb ⥤ Cc) [H.Full] [H.Faithful]
    (iso : Fa ⋙ H ≅ Ga ⋙ H) (X : Ca) :
    H.map ((Functor.fullyFaithfulCancelRight H iso).hom.app X) = iso.hom.app X := by
  rw [Functor.fullyFaithfulCancelRight_hom_app]
  exact CategoryTheory.Functor.map_preimage _ _

private theorem ι_map_singlePlusToCochainQuotientIso (M : A) :
    (HomotopyCategory.Plus.ι A).map ((singlePlusToCochainQuotientIso (A := A)).hom.app M) =
      (HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M := by
  dsimp only [singlePlusToCochainQuotientIso]
  rw [map_fullyFaithfulCancelRight_hom_app]
  exact (Category.comp_id ((HomotopyCategory.Plus.singleFunctorCompιIso A 0).hom.app M ≫
      (HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M)).trans
    (Category.id_comp _)

private theorem resolutionDerivedIso_hom_eq' {M : A} (I : InjectiveResolution M) :
    (resolutionDerivedIso I).hom =
      (singleQhIso (C := A) 0).hom.app M ≫
        DerivedCategory.Plus.Qh.map ((singlePlusToCochainQuotientIso (A := A)).hom.app M) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)) := by
  dsimp only [resolutionDerivedIso]
  simp

private theorem Q_map_resolutionSingleHom {M : A} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.map (resolutionDerivedIso I).hom ≫
        (DerivedCategory.quotientCompQhIso A).hom.app
          (I.cocomplex.extend ComplexShape.embeddingUpNat) =
      DerivedCategory.Q.map (resolutionSingleHom I) := by
  have h1 : DerivedCategory.Plus.ι.map
      ((singleQhIso (C := A) 0).hom.app M) =
      (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M :=
    map_fullyFaithfulCancelRight_hom_app DerivedCategory.Plus.ι _ M
  have h2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((singlePlusToCochainQuotientIso (A := A)).hom.app M)) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) :=
    congrArg (fun u => DerivedCategory.Qh.map u) (ι_map_singlePlusToCochainQuotientIso M)
  have h4 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I)) := rfl
  have h3 := DerivedCategory.quotientCompQhIso_hom_naturality (resolutionSingleHom I)
  have key : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app
        ((CochainComplex.singleFunctor A 0).obj M) =
      𝟙 ((DerivedCategory.singleFunctor A 0).obj M) := by
    have e : DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have hq : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M =
        (DerivedCategory.quotientCompQhIso A).inv.app
          ((CochainComplex.singleFunctor A 0).obj M) ≫ 𝟙 _ := rfl
    exact (hq.trans (Category.comp_id _) =≫ _).trans
      ((whisker_eq _ ((e =≫ _).trans (Category.id_comp _))).trans (Iso.inv_hom_id_app _ _))
  rw [resolutionDerivedIso_hom_eq', CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, h1, h2, h4]
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _)) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ h3)) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _).symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact (eq_whisker key _).trans (Category.id_comp _)

private def extendMapHomologyIso (K : CochainComplex A ℕ) (n : ℕ) :
    (HomotopyCategory.homologyFunctor B (ComplexShape.up ℕ) n).obj
        ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
          ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K)) ≅
      (HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)).obj
        ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((embeddingUpNat.extendHomotopyFunctor A).obj
            ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K))) :=
  ((HomotopyCategory.extendHomologyFunctorIso (C := B) embeddingUpNat n (n : ℤ) rfl).app
    ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
      ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K))).symm ≪≫
    (HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)).mapIso
      ((F.mapHomotopyCategoryExtendIso embeddingUpNat).app
        ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K))

private theorem derivedPlusToStandardObjOfResolution_eq_trans
    {M : A} (I : InjectiveResolution M) (n : ℕ) :
    derivedPlusToStandardObjOfResolution F I n =
      derivedPlusResolutionHomologyIso F I n ≪≫
        extendedHomologyIso F I.cocomplex n ≪≫ (I.isoRightDerivedObj F n).symm := rfl

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Same-module private source port from the exact ea584 StandardComparison proof.
Apache-2.0; source only, Native unperformed. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {A : Type*} {B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

private theorem resolutionDerivedIso_hom_eq (M : A) :
    (resolutionDerivedIso (injectiveResolution M)).hom =
      (singleIsoResPlusQh (C := A)).hom.app M := by
  apply DerivedCategory.Plus.ι.map_injective
  have h1 := Q_map_resolutionSingleHom (injectiveResolution M)
  have hq : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M =
      (DerivedCategory.quotientCompQhIso A).inv.app ((CochainComplex.singleFunctor A 0).obj M) ≫
        𝟙 _ := rfl
  have h3 := DerivedCategory.quotientCompQhIso_hom_naturality (injectiveResolution M).ι'
  have key : DerivedCategory.Plus.ι.map ((singleIsoResPlusQh (C := A)).hom.app M) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app
        ((injectiveResolution M).cocomplex.extend ComplexShape.embeddingUpNat) =
      DerivedCategory.Q.map (resolutionSingleHom (injectiveResolution M)) := by
    have hs : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M ≫
        (DerivedCategory.quotientCompQhIso A).hom.app ((CochainComplex.singleFunctor A 0).obj M) =
        𝟙 _ := (eq_whisker hq _).trans ((eq_whisker (Category.comp_id _) _).trans
          (Iso.inv_hom_id_app _ _))
    refine (eq_whisker (ι_map_singleIsoResPlusQh_hom_app_eq (C := A) M) _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ h3).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker hs _).trans (Category.id_comp _))
  exact (cancel_mono ((DerivedCategory.quotientCompQhIso A).app
    ((injectiveResolution M).cocomplex.extend ComplexShape.embeddingUpNat)).hom).mp
      (h1.trans key.symm)

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in


private theorem mapExtendIso_inv_eq_derivedMapExtendIso_hom (K : CochainComplex A ℕ) :
    (mapExtendIso F ComplexShape.embeddingUpNat K).inv =
      (derivedMapExtendIso F ComplexShape.embeddingUpNat K).hom := rfl

private theorem conj_aux {C : Type*} [Category* C] {T S S' T' U V : C} (ai : T ⟶ S)
    (ahX : S ⟶ T) (Hqf : S ⟶ S') (one : S' ⟶ S') (ahY : S' ⟶ T') (g g' : T ⟶ T') (e : T' ⟶ U)
    (k : U ⟶ V) (hone : one = 𝟙 _) (hnat : Hqf ≫ ahY = ahX ≫ g) (hg : g = g')
    (hinv : ai ≫ ahX = 𝟙 _) :
    ai ≫ (Hqf ≫ one ≫ ahY ≫ e ≫ k) = 𝟙 _ ≫ (g' ≫ e) ≫ k := by
  subst hone hg
  rw [Category.id_comp, ← Category.assoc Hqf, hnat]
  simp only [Category.assoc, reassoc_of% hinv, Category.id_comp]

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in



private theorem homotopyExtendHomologyIso_hom_app (L : CochainComplex B ℕ) (n : ℕ) :
    (HomotopyCategory.extendHomologyFunctorIso (C := B) embeddingUpNat n (n : ℤ) rfl).hom.app
        ((HomotopyCategory.quotient B (up ℕ)).obj L) =
      (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
          (L.extend embeddingUpNat) ≫
        (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
          (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L := by
  let P : HomotopyCategory B (up ℕ) ⥤ B :=
    embeddingUpNat.extendHomotopyFunctor B ⋙ HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)
  let Q : HomotopyCategory B (up ℕ) ⥤ B := HomotopyCategory.homologyFunctor B (up ℕ) n
  let E : HomotopyCategory.quotient B (up ℕ) ⋙ P ≅
      HomotopyCategory.quotient B (up ℕ) ⋙ Q :=
    (Functor.associator (HomotopyCategory.quotient B (up ℕ))
        (embeddingUpNat.extendHomotopyFunctor B)
        (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (embeddingUpNat.extendHomotopyFunctorFactors B)
        (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)) ≪≫
      Functor.associator (embeddingUpNat.extendFunctor B)
        (HomotopyCategory.quotient B (up ℤ))
        (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)) ≪≫
      Functor.isoWhiskerLeft (embeddingUpNat.extendFunctor B)
        (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)) ≪≫
      HomologicalComplex.extendHomologyFunctorIso embeddingUpNat n (n : ℤ) rfl ≪≫
      (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).symm
  have hstart :
      (HomotopyCategory.extendHomologyFunctorIso (C := B) embeddingUpNat n (n : ℤ) rfl).hom.app
          ((HomotopyCategory.quotient B (up ℕ)).obj L) =
        (Quotient.natTransLift (homotopic B (up ℕ)) E.hom).app
          ((HomotopyCategory.quotient B (up ℕ)).obj L) := rfl
  have hgetter := Quotient.natTransLift_app (homotopic B (up ℕ)) P Q E.hom L
  have hf : (embeddingUpNat.extendHomotopyFunctorFactors B).hom.app L = 𝟙 _ := rfl
  have hcomponent : E.hom.app L =
      (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
          (L.extend embeddingUpNat) ≫
        (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
          (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L := by
    simp only [E, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, HomologicalComplex.extendHomologyFunctorIso_hom_app,
      hf]
    have hmap := (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)).map_id
      ((HomotopyCategory.quotient B (up ℕ) ⋙ embeddingUpNat.extendHomotopyFunctor B).obj L)
    dsimp only [ComplexShape.Embedding.extendFunctor, Functor.comp_obj] at hmap ⊢
    have hfirst :
        𝟙 ((HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)).obj
          ((embeddingUpNat.extendHomotopyFunctor B).obj ((HomotopyCategory.quotient B (up ℕ)).obj L))) ≫
          (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)).map
            (𝟙 ((embeddingUpNat.extendHomotopyFunctor B).obj
              ((HomotopyCategory.quotient B (up ℕ)).obj L))) = 𝟙 _ :=
      (congrArg (fun z => 𝟙 _ ≫ z) hmap).trans (Category.id_comp _)
    have htail : (HomologicalComplex.extendHomologyFunctorIso embeddingUpNat n (n : ℤ) rfl).hom.app L =
        (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom := rfl
    have h := congrArg (fun z => z ≫
      ((HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
        (L.extend embeddingUpNat) ≫
          (HomologicalComplex.extendHomologyFunctorIso embeddingUpNat n (n : ℤ) rfl).hom.app L ≫
            (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L)) hfirst
    have hstep :
        𝟙 ((HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)).obj
          ((embeddingUpNat.extendHomotopyFunctor B).obj ((HomotopyCategory.quotient B (up ℕ)).obj L))) ≫
        (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)).map
          (𝟙 ((embeddingUpNat.extendHomotopyFunctor B).obj
            ((HomotopyCategory.quotient B (up ℕ)).obj L))) ≫
        (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
          (L.extend embeddingUpNat) ≫
        (HomologicalComplex.extendHomologyFunctorIso embeddingUpNat n (n : ℤ) rfl).hom.app L ≫
        (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L =
      𝟙 _ ≫ (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
        (L.extend embeddingUpNat) ≫
        (HomologicalComplex.extendHomologyFunctorIso embeddingUpNat n (n : ℤ) rfl).hom.app L ≫
        (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L := by
      simpa only [Category.assoc] using h
    exact hstep.trans ((Category.id_comp _).trans
      (congrArg (fun z => (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
        (L.extend embeddingUpNat) ≫ z ≫
          (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L) htail))
  exact hstart.trans (hgetter.trans hcomponent)

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in

private theorem homologyFunctorFactors_inv_extendMapHomologyIso_inv
    (K : CochainComplex A ℕ) (n : ℕ) :
    (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).inv.app
        ((F.mapHomologicalComplex (up ℤ)).obj (K.extend ComplexShape.embeddingUpNat)) ≫
      (extendMapHomologyIso F K n).inv =
    (homologyFunctorObjIso _ (n : ℤ)).hom ≫ (extendedHomologyTailIso F K n).hom ≫
      (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app
        ((F.mapHomologicalComplex (up ℕ)).obj K) := by
  let L : CochainComplex B ℕ := (F.mapHomologicalComplex (up ℕ)).obj K
  let T : CochainComplex B ℤ := (F.mapHomologicalComplex (up ℤ)).obj (K.extend embeddingUpNat)
  let E : L.extend embeddingUpNat ≅ T := mapExtendIso F embeddingUpNat K
  let H := HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)
  let a := HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)
  let b := HomotopyCategory.homologyFunctorFactors B (up ℕ) n
  have he : (F.mapHomotopyCategoryExtendIso embeddingUpNat).app
      ((HomotopyCategory.quotient A (up ℕ)).obj K) =
      (HomotopyCategory.quotient B (up ℤ)).mapIso E := by
    apply Iso.ext
    exact F.mapHomotopyCategoryExtendIso_hom_app embeddingUpNat K
  have hinv : (F.mapHomotopyCategoryExtendIso embeddingUpNat).inv.app
      ((HomotopyCategory.quotient A (up ℕ)).obj K) =
      (HomotopyCategory.quotient B (up ℤ)).map E.inv := congrArg Iso.inv he
  have hstart : (extendMapHomologyIso F K n).inv =
      H.map ((HomotopyCategory.quotient B (up ℤ)).map E.inv) ≫
        (HomotopyCategory.extendHomologyFunctorIso (C := B) embeddingUpNat n (n : ℤ) rfl).hom.app
          ((HomotopyCategory.quotient B (up ℕ)).obj L) := by
    simp only [extendMapHomologyIso, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_inv, Iso.app_inv, hinv]
    rfl
  have hext := homotopyExtendHomologyIso_hom_app L n
  have hnat := a.hom.naturality E.inv
  have hcalc := conj_aux (a.inv.app T) (a.hom.app T)
    (H.map ((HomotopyCategory.quotient B (up ℤ)).map E.inv)) (𝟙 _)
    (a.hom.app (L.extend embeddingUpNat))
    (HomologicalComplex.homologyMap E.inv (n : ℤ))
    (HomologicalComplex.homologyMap E.inv (n : ℤ))
    (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom
    (b.inv.app L) rfl hnat rfl (Iso.inv_hom_id_app a T)
  rw [hstart, hext]
  have htail : (extendedHomologyTailIso F K n).hom =
      HomologicalComplex.homologyMap E.inv (n : ℤ) ≫
        (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom := by
    dsimp only [extendedHomologyTailIso, derivedMapExtendIso, Iso.trans_hom,
      HomologicalComplex.homologyMapIso_hom, Iso.symm_hom, E, L]
    rfl
  rw [htail]
  simpa only [homologyFunctorObjIso, Iso.refl_hom, a, b, T, L,
    Category.assoc, Category.id_comp] using hcalc


private theorem comp_map_eq_of_eq_id {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {X : C} {f : X ⟶ X} (hf : f = 𝟙 X) {Y : D} (u : Y ⟶ G.obj X) : u ≫ G.map f = u := by
  rw [hf, CategoryTheory.Functor.map_id, Category.comp_id]

omit [HasDerivedCategory A] [HasDerivedCategory B] in


private theorem isoRightDerivedObj_inv_injectiveResolution (M : A) (n : ℕ) :
    ((injectiveResolution M).isoRightDerivedObj F n).inv =
      (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app
        ((F.mapHomologicalComplex (up ℕ)).obj (injectiveResolution M).cocomplex) := by
  have e : (injectiveResolution M).iso.inv = 𝟙 _ :=
    HomotopyCategory.eq_of_homotopy _ _ (InjectiveResolution.descIdHomotopy _ _)
  have h : ((injectiveResolution M).isoRightDerivedToHomotopyCategoryObj F).inv = 𝟙 _ := by
    change (F.mapHomotopyCategoryFactors (up ℕ)).inv.app _ ≫
      (F.mapHomotopyCategory (up ℕ)).map (injectiveResolution M).iso.inv = 𝟙 _
    exact comp_map_eq_of_eq_id (F.mapHomotopyCategory (up ℕ)) e _
  change (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app _ ≫
    (HomotopyCategory.homologyFunctor B (up ℕ) n).map
      ((injectiveResolution M).isoRightDerivedToHomotopyCategoryObj F).inv = _
  exact comp_map_eq_of_eq_id (HomotopyCategory.homologyFunctor B (up ℕ) n) h _

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in


private theorem assemble_aux {C : Type*} [Category* C]
    {X₀ X₁ X₂ X₃ Y₁ Y₂ Y₃ Y₄ X₄ : C}
    (a a' : X₀ ⟶ X₁) (b b' : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄)
    (p : X₂ ⟶ Y₁) (q : Y₁ ⟶ Y₂) (r : Y₂ ⟶ X₃) (s : Y₂ ⟶ Y₃) (t : Y₃ ⟶ Y₄) (u u' : Y₄ ⟶ X₄)
    (dd : X₀ ⟶ X₂) (e : X₂ ⟶ Y₄)
    (ha : a = a') (hb : b = b') (hc : c = p ≫ q ≫ r) (hrd : r ≫ d = s ≫ t ≫ u')
    (hdd : dd = a' ≫ b') (he : e = p ≫ q ≫ s ≫ t) (hu : u' = u) :
    (a ≫ b ≫ c) ≫ d = dd ≫ e ≫ u := by
  subst ha hb hc hdd he hu
  simp only [Category.assoc, hrd]


private theorem rightDerivedIso_inv_app_eq (n : ℕ) (M : A) :
    (rightDerivedIso F n).inv.app M = (derivedPlusToStandardObj F M n).hom := by
  have h1 : (rightDerivedIso F n).inv.app M =
      (rightDerivedPlusIsoRes F n).hom.app M ≫ (rightDerivedIsoRes F n).inv.app M := rfl
  rw [h1, rightDerivedPlusIsoRes_hom_app, derivedPlusToStandardObj,
    derivedPlusToStandardObjOfResolution_eq_trans]
  set I := injectiveResolution M
  set L := (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend ComplexShape.embeddingUpNat)
  have hunit : (resDerivedIso F).inv.app M =
      CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app (resPlus.obj M)) :=
    IsIso.eq_inv_of_hom_inv_id ((resDerivedIso F).hom_inv_id_app M)
  have hplus : (plusHomologyIso (D := B) (n : ℤ)).hom.app
      (F.mapHomotopyCategoryPlus.obj (resPlus.obj M)) =
      (DerivedCategory.homologyFunctor B (n : ℤ)).map
          ((DerivedCategory.quotientCompQhIso B).hom.app L) ≫
        (DerivedCategory.homologyFunctorFactors B (n : ℤ)).hom.app L ≫
          (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).inv.app L := by
    refine ((eq_whisker (CategoryTheory.Functor.map_id _ _) _).trans
      (Category.id_comp _)).trans ?_
    exact DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj (C := B) L (n : ℤ)
  have htail := homologyFunctorFactors_inv_extendMapHomologyIso_inv F I.cocomplex n
  have hiso := isoRightDerivedObj_inv_injectiveResolution F M n
  have hd : (derivedPlusResolutionHomologyIso F I n).hom =
      (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom) ≫
        (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).map
          (CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app
            ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))) :=
    CategoryTheory.Functor.map_comp _ _ _
  exact assemble_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (congrArg (fun φ => (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).map
      (F.rightDerivedFunctorPlus.map φ)) (resolutionDerivedIso_hom_eq M).symm)
    (congrArg (fun φ => (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).map φ) hunit)
    hplus htail hd rfl hiso.symm



end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Native cochain-unit normal form. This is a private same-module draft; it uses
only the public native component formula and its identity comparison. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private theorem nativeCochainUnit_app (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
          F.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K) := by
  have hcomparison : F.quotientCompMapHomotopyCategoryPlusIso.inv.app K =
      𝟙 ((F.mapCochainComplexPlus ⋙ HomotopyCategory.Plus.quotient D).obj K) := rfl
  have hmap : DerivedCategory.Plus.Qh.map
      (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) = 𝟙 _ :=
    (congrArg DerivedCategory.Plus.Qh.map hcomparison).trans (DerivedCategory.Plus.Qh.map_id _)
  have hnative := F.rightDerivedFunctorPlusUnit_app K
  have hcomponent := congrArg
    (fun z => (DerivedCategory.Plus.quotientCompQhIso D).inv.app
        (F.mapCochainComplexPlus.obj K) ≫ z ≫
      F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
        F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)) hmap
  have hunitId :
      𝟙 (DerivedCategory.Plus.Qh.obj
        ((F.mapCochainComplexPlus ⋙ HomotopyCategory.Plus.quotient D).obj K)) ≫
          F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) =
      F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) :=
    Category.id_comp _
  have hfinish := congrArg (fun z =>
    (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫ z ≫
      F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)) hunitId
  have hstep :
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
          F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
            F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K) =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
          F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K) := by
    exact hcomponent.trans (by simpa only [Category.assoc] using hfinish)
  exact hnative.trans hstep

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Actual-unit resolution chase adapted from exact AxiomMath/Stacks ea584
StandardComparisonUnit, Apache-2.0. Private source only; no result premise. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

private def derivedPlusResolutionIso {M : A} (I : InjectiveResolution M) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj M) ≅
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm

private def resolutionDerivedComparison {M : A} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj M)) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) :=
  DerivedCategory.Plus.ι.mapIso (derivedPlusResolutionIso F I) ≪≫
    (DerivedCategory.quotientCompQhIso B).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat))

private theorem resolutionDerivedComparison_hom {M : A} (I : InjectiveResolution M) :
    (resolutionDerivedComparison F I).hom =
      DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).hom ≫
        (DerivedCategory.quotientCompQhIso B).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat)) := rfl

private theorem ι_map_quotientCompQhIso_hom_app (K : CochainComplex.Plus A) :
    DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.quotientCompQhIso A).hom.app K) =
      (DerivedCategory.quotientCompQhIso A).hom.app K.obj := rfl

private theorem ι_map_quotientCompQhIso_inv_app (K : CochainComplex.Plus A) :
    DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.quotientCompQhIso A).inv.app K) =
      (DerivedCategory.quotientCompQhIso A).inv.app K.obj := rfl

private theorem comp_eq_of_mono {C : Type*} [Category* C] {p q r s : C} (a a' : p ⟶ q) (b : q ⟶ r)
    (m : r ⟶ s) [Mono m] (t : q ⟶ s) (x : p ⟶ r) (ha : a = a') (hb : b ≫ m = t)
    (hx : x ≫ m = a' ≫ t) : a ≫ b = x := by
  rw [← cancel_mono m, Category.assoc, hb, ha, hx]


private theorem unit_cancel {C D : Type*} [Category* C] [Category* D] (R : C ⥤ D) {p q x : C}
    {o r s : D} (i : o ⟶ r) (u : r ⟶ R.obj p) (a : p ⟶ q) (b : q ⟶ x) (c : p ⟶ x)
    (u' : s ⟶ R.obj x) [IsIso u'] (v : r ⟶ s) (hJ : a ≫ b = c) (hn : v ≫ u' = u ≫ R.map c) :
    (i ≫ u ≫ R.map a) ≫ R.map b ≫ CategoryTheory.inv u' = i ≫ v := by
  rw [Category.assoc, Category.assoc, ← Category.assoc (R.map a), ← R.map_comp, hJ,
    ← Category.assoc u, ← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]



private theorem unit_assemble_aux {C D : Type*} [Category* C] [Category* D] (ι : C ⥤ D)
    {a b c e : C} {z : D} (u : a ⟶ b) (d : b ⟶ c) (x : a ⟶ e) (y : e ⟶ c) (q : ι.obj c ⟶ z)
    (x' : ι.obj a ⟶ ι.obj e) (y' : ι.obj e ⟶ ι.obj c) (q₀ : ι.obj e ⟶ ι.obj a)
    (m : ι.obj a ⟶ z) (hU : u ≫ d = x ≫ y) (hx : ι.map x = x') (hy : ι.map y = y')
    (hN : y' ≫ q = q₀ ≫ m) (hxx : x' ≫ q₀ = 𝟙 _) : ι.map u ≫ ι.map d ≫ q = m := by
  rw [← Category.assoc, ← ι.map_comp, hU, ι.map_comp, hx, hy, Category.assoc, hN,
    ← Category.assoc, hxx, Category.id_comp]





private theorem ι_map_unit_comp_resolutionDerivedComparison_hom
    {M : A} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.map
        (F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := A)).obj M)) ≫
      (resolutionDerivedComparison F I).hom =
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (resolutionSingleHom I)) := by
  have hJ : (DerivedCategory.Plus.quotientCompQhIso A).hom.app
      ((singleCochainPlusFunctor (A := A)).obj M) ≫
      (resolutionDerivedIso I).hom = DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)) := by
    apply DerivedCategory.Plus.ι.map_injective
    have h₁ := ι_map_quotientCompQhIso_hom_app ((singleCochainPlusFunctor (A := A)).obj M)
    have h₂ := Q_map_resolutionSingleHom I
    have h₃ := DerivedCategory.quotientCompQhIso_hom_naturality (resolutionSingleHom I)
    refine (DerivedCategory.Plus.ι.map_comp _ _).trans ?_
    exact @comp_eq_of_mono _ _ _ _ _ _ _ _ _ _ (inferInstanceAs (Mono
      ((DerivedCategory.quotientCompQhIso A).app
        (I.cocomplex.extend ComplexShape.embeddingUpNat)).hom)) _ _ h₁ h₂ h₃
  have hU : F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := A)).obj M) ≫
      (derivedPlusResolutionIso F I).hom =
      (DerivedCategory.Plus.quotientCompQhIso B).inv.app
          (F.mapCochainComplexPlus.obj ((singleCochainPlusFunctor (A := A)).obj M)) ≫
        DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map
          ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) := by
    have hn := F.rightDerivedFunctorPlusUnith.naturality
      ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))
    simp only [Functor.comp_map] at hn
    rw [nativeCochainUnit_app]
    change _ ≫ (F.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom ≫
      CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))) = _
    exact unit_cancel F.rightDerivedFunctorPlus _ _ _ _ _ _ _ hJ hn
  have hN := DerivedCategory.quotientCompQhIso_hom_naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (resolutionSingleHom I))
  rw [resolutionDerivedComparison_hom]
  exact unit_assemble_aux DerivedCategory.Plus.ι _ _ _ _ _ _ _ _ _ hU
    (show DerivedCategory.Plus.ι.map
        ((DerivedCategory.Plus.quotientCompQhIso B).inv.app
          (F.mapCochainComplexPlus.obj ((singleCochainPlusFunctor (A := A)).obj M))) =
      (DerivedCategory.quotientCompQhIso B).inv.app
        ((F.mapHomologicalComplex (up ℤ)).obj ((CochainComplex.singleFunctor A 0).obj M))
      from rfl) rfl hN (Iso.inv_hom_id_app _ _)



/-- The coefficient object maps into the cycles of its mapped degree-zero singleton. -/
def singleCyclesHom (M : A) :
    F.obj M ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor A 0).obj M)).cycles 0 :=
  HomologicalComplex.liftCycles _
    (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv) 1 (by simp) (by simp)

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in

@[reassoc (attr := simp)]
theorem singleCyclesHom_iCycles (M : A) :
    singleCyclesHom F M ≫ HomologicalComplex.iCycles _ 0 =
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in


private theorem map_resolutionSingleHom_f_zero (M : A) (I : InjectiveResolution M) :
    F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (resolutionSingleHom I) ≫
          (derivedMapExtendIso F ComplexShape.embeddingUpNat I.cocomplex).hom).f 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom =
      F.map (I.ι.f 0) := by
  have hf : ComplexShape.embeddingUpNat.f 0 = 0 := rfl
  let T : CochainComplex B ℤ := (F.mapHomologicalComplex (up ℤ)).obj
    (I.cocomplex.extend embeddingUpNat)
  let L : CochainComplex B ℕ := (F.mapHomologicalComplex (up ℕ)).obj I.cocomplex
  let g : (F.mapHomologicalComplex (up ℤ)).obj
      ((CochainComplex.singleFunctor A 0).obj M) ⟶ T :=
    (F.mapHomologicalComplex (up ℤ)).map (resolutionSingleHom I)
  let d : T ⟶ L.extend embeddingUpNat :=
    ((F.mapHomologicalComplexExtendIso embeddingUpNat).app I.cocomplex).inv
  have hι : (resolutionSingleHom I).f 0 ≫
      (I.cocomplex.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom =
    (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom ≫ I.ι.f 0 := by
    dsimp only [resolutionSingleHom]
    rw [HomologicalComplex.comp_f,
      HomologicalComplex.extendSingleIso_inv_f _ _ _ _ hf,
      HomologicalComplex.extendMap_f _ _ hf]
    have hNat : (HomologicalComplex.singleObjXSelf (up ℕ) 0 M).inv = 𝟙 M := rfl
    dsimp only [CochainComplex.single₀, HomologicalComplex.single] at hNat ⊢
    have htarget := Iso.inv_hom_id
      (HomologicalComplex.extendXIso I.cocomplex embeddingUpNat hf)
    have hsource := Iso.inv_hom_id
      (HomologicalComplex.extendXIso ((CochainComplex.single₀ A).obj M) embeddingUpNat hf)
    dsimp only [CochainComplex.single₀, HomologicalComplex.single] at hsource
    have htarget' := congrArg (fun z =>
      ((HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom ≫
        (HomologicalComplex.extendXIso ((CochainComplex.single₀ A).obj M) embeddingUpNat hf).inv) ≫
          (HomologicalComplex.extendXIso ((CochainComplex.single₀ A).obj M) embeddingUpNat hf).hom ≫
            I.ι.f 0 ≫ z) htarget
    have hsource' := congrArg (fun z => (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom ≫
      z ≫ I.ι.f 0) hsource
    have htargetStep :
        (((HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom ≫
          (HomologicalComplex.extendXIso ((CochainComplex.single₀ A).obj M) embeddingUpNat hf).inv) ≫
          (HomologicalComplex.extendXIso ((CochainComplex.single₀ A).obj M) embeddingUpNat hf).hom ≫
          I.ι.f 0 ≫ (I.cocomplex.extendXIso embeddingUpNat hf).inv) ≫
          (I.cocomplex.extendXIso embeddingUpNat hf).hom =
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom ≫
        ((HomologicalComplex.extendXIso ((CochainComplex.single₀ A).obj M) embeddingUpNat hf).inv ≫
          (HomologicalComplex.extendXIso ((CochainComplex.single₀ A).obj M) embeddingUpNat hf).hom) ≫
          I.ι.f 0 := by
      simpa only [Category.assoc, hNat, Category.id_comp, Category.comp_id] using htarget'
    exact htargetStep.trans
      (by simpa only [Category.assoc, Category.comp_id, Category.id_comp] using hsource')
  have hraw : (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      (resolutionSingleHom I).f 0 ≫
      (I.cocomplex.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom = I.ι.f 0 := by
    have hι' := congrArg (fun z =>
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫ z) hι
    dsimp only [CochainComplex.single₀, CochainComplex.singleFunctor,
      HomologicalComplex.single] at hι' ⊢
    have hcancel := Iso.inv_hom_id (HomologicalComplex.singleObjXSelf (up ℤ) 0 M)
    have hfinish := congrArg (fun z => z ≫ I.ι.f 0) hcancel
    have hstep : (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
        (resolutionSingleHom I).f 0 ≫ (I.cocomplex.extendXIso embeddingUpNat hf).hom =
      ((HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom) ≫ I.ι.f 0 := by
      simpa only [Category.assoc] using hι'
    exact hstep.trans (hfinish.trans (Category.id_comp _))
  have hd : d.f 0 ≫ (L.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom =
      F.map (I.cocomplex.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom :=
    mapExtendIso_inv_f_eq F embeddingUpNat I.cocomplex 0 0 hf
  change F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      (g ≫ d).f 0 ≫ (L.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom = _
  rw [HomologicalComplex.comp_f, Category.assoc, hd]
  have hg : g.f 0 = F.map ((resolutionSingleHom I).f 0) := rfl
  have hmap := congrArg F.map hraw
  have hchart : F.map ((HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      (resolutionSingleHom I).f 0 ≫ (I.cocomplex.extendXIso embeddingUpNat hf).hom) =
    F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      F.map ((resolutionSingleHom I).f 0) ≫ F.map (I.cocomplex.extendXIso embeddingUpNat hf).hom := by
    simp only [CategoryTheory.Functor.map_comp]
  exact (congrArg (fun z => F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
    z ≫ F.map (I.cocomplex.extendXIso embeddingUpNat hf).hom) hg).trans
      (hchart.symm.trans hmap)



private theorem chase_aux {C : Type*} [Category* C] {p s z₁ z₂ k e x : C} (cyc : p ⟶ z₁)
    (c : z₁ ⟶ z₂) (eI : z₂ ⟶ k) (iK : k ⟶ x) (iE : z₂ ⟶ e) (xI : e ⟶ x) (iS : z₁ ⟶ s)
    (φ : s ⟶ e) (g : p ⟶ s) (X : p ⟶ x) (hE : eI ≫ iK = iE ≫ xI) (hC : c ≫ iE = iS ≫ φ)
    (hS : cyc ≫ iS = g) (hg : g ≫ φ ≫ xI = X) : (cyc ≫ c ≫ eI) ≫ iK = X := by
  rw [Category.assoc, Category.assoc, hE, reassoc_of% hC, reassoc_of% hS, hg]

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in

private theorem toRightDerivedZero'_eq (M : A) (I : InjectiveResolution M) :
    I.toRightDerivedZero' F =
      singleCyclesHom F M ≫ HomologicalComplex.cyclesMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (resolutionSingleHom I) ≫
          (derivedMapExtendIso F ComplexShape.embeddingUpNat I.cocomplex).hom) 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendCyclesIso
          ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom := by
  rw [← cancel_mono (HomologicalComplex.iCycles _ 0)]
  exact (I.toRightDerivedZero'_comp_iCycles F).trans (chase_aux _ _ _ _ _ _ _ _ _ _
    (HomologicalComplex.extendCyclesIso_hom_iCycles _ _ _)
    (HomologicalComplex.cyclesMap_i _ _) (singleCyclesHom_iCycles F M)
    (map_resolutionSingleHom_f_zero F M I)).symm



private theorem key_aux {C : Type*} [Category* C] {p z h₁ d₁ d₂ d₃ d₄ h₂ h₃ H zE zK : C}
    (cyc : p ⟶ z) (πs : z ⟶ h₁) (fi : h₁ ⟶ d₁) (u : d₁ ⟶ d₂) (a : d₂ ⟶ d₃) (q : d₃ ⟶ d₄)
    (fh : d₄ ⟶ h₂) (m : h₂ ⟶ h₃) (eh : h₃ ⟶ H) (Qg : d₁ ⟶ d₄) (hg : h₁ ⟶ h₂) (cm : z ⟶ zE)
    (eC : zE ⟶ zK) (πK : zK ⟶ H) (d' : p ⟶ zK)
    (k₁ : u ≫ a ≫ q = Qg) (k₂ : fi ≫ Qg ≫ fh = hg) (k₃ : πs ≫ hg ≫ m ≫ eh = cm ≫ eC ≫ πK)
    (k₄ : cyc ≫ cm ≫ eC = d') :
    (cyc ≫ πs ≫ fi ≫ u) ≫ a ≫ q ≫ fh ≫ 𝟙 _ ≫ m ≫ eh = d' ≫ πK := by
  simp only [Category.assoc, Category.id_comp]
  rw [reassoc_of% k₁, reassoc_of% k₂, k₃, reassoc_of% k₄]


private theorem map_three {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D) {p q r s : C}
    (x : p ⟶ q) (y : q ⟶ r) (z : r ⟶ s) (yz : q ⟶ s) (w : p ⟶ s) (hyz : yz = y ≫ z)
    (h : x ≫ yz = w) : H.map x ≫ H.map y ≫ H.map z = H.map w := by
  rw [← H.map_comp, ← H.map_comp, ← hyz, h]



private theorem finish_aux {C : Type*} [Category* C] {p q r s t : C} (T : p ⟶ q) (E : r ≅ q)
    (R : p ⟶ r) (a : r ⟶ s) (b : s ⟶ t) (c : t ⟶ q) (d : p ⟶ t) (hE : E.hom = a ≫ b ≫ c)
    (hT : T = d ≫ c) (key : R ≫ a ≫ b = d) : T ≫ E.inv = R := by
  rw [Iso.comp_inv_eq, hE, hT, ← key]
  simp only [Category.assoc]





private theorem toRightDerivedZero_comp_computedComparison_inv (M : A) :
    F.toRightDerivedZero.app M ≫ (derivedPlusToStandardObj F M 0).inv =
      singleCyclesHom F M ≫ HomologicalComplex.homologyπ _ 0 ≫
        (DerivedCategory.homologyFunctorFactors B 0).inv.app _ ≫
        (DerivedCategory.Plus.homologyFunctor B 0).map
          (F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := A)).obj M)) := by
  let I := injectiveResolution M
  have e₀ : (derivedPlusToStandardObj F M 0).inv =
      (derivedPlusToStandardObjOfResolution F I 0).inv :=
    rfl
  let g : (F.mapHomologicalComplex (up ℤ)).obj
      ((CochainComplex.singleFunctor A 0).obj M) ⟶
        (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat) :=
    (F.mapHomologicalComplex (up ℤ)).map (resolutionSingleHom I)
  let d : (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat) ⟶
      ((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extend embeddingUpNat :=
    (derivedMapExtendIso F embeddingUpNat I.cocomplex).hom
  have k₁ := map_three (DerivedCategory.homologyFunctor B 0) _ _ _ _ _
    (resolutionDerivedComparison_hom F I) (ι_map_unit_comp_resolutionDerivedComparison_hom F I)
  have k₂ : (DerivedCategory.homologyFunctorFactors B 0).inv.app _ ≫
      (DerivedCategory.homologyFunctor B 0).map (DerivedCategory.Q.map g) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app _ =
      HomologicalComplex.homologyMap g 0 := by
    rw [← Functor.comp_map, (DerivedCategory.homologyFunctorFactors B 0).hom.naturality,
      Iso.inv_hom_id_app_assoc]
    rfl
  have k₃ : HomologicalComplex.homologyπ _ 0 ≫ HomologicalComplex.homologyMap g 0 ≫
      HomologicalComplex.homologyMap d 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
          ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom =
      HomologicalComplex.cyclesMap (g ≫ d) 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendCyclesIso
          ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom ≫
        HomologicalComplex.homologyπ _ 0 := by
    have hx := HomologicalComplex.homologyπ_extendHomologyIso_hom
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ComplexShape.embeddingUpNat
        (j := 0) (j' := 0) rfl
    have hg := HomologicalComplex.homologyπ_naturality g 0
    have hd := HomologicalComplex.homologyπ_naturality d 0
    have hm := HomologicalComplex.cyclesMap_comp g d 0
    have hfirst := congrArg (fun z => z ≫ HomologicalComplex.homologyMap d 0 ≫
      (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
        embeddingUpNat (j := 0) (j' := 0) rfl).hom) hg
    have hsecond := congrArg (fun z => HomologicalComplex.cyclesMap g 0 ≫ z ≫
      (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
        embeddingUpNat (j := 0) (j' := 0) rfl).hom) hd
    have hthird := congrArg (fun z => z ≫
      ((((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extend embeddingUpNat).homologyπ 0 ≫
        (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
          embeddingUpNat (j := 0) (j' := 0) rfl).hom)) hm.symm
    have hfourth := congrArg (fun z => HomologicalComplex.cyclesMap (g ≫ d) 0 ≫ z) hx
    calc
      _ = HomologicalComplex.cyclesMap g 0 ≫
          ((F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat)).homologyπ 0 ≫
            HomologicalComplex.homologyMap d 0 ≫
              (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
                embeddingUpNat (j := 0) (j' := 0) rfl).hom := by
        simpa only [Category.assoc] using hfirst
      _ = (HomologicalComplex.cyclesMap g 0 ≫ HomologicalComplex.cyclesMap d 0) ≫
          ((((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extend embeddingUpNat).homologyπ 0 ≫
            (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
              embeddingUpNat (j := 0) (j' := 0) rfl).hom) := by
        simpa only [Category.assoc] using hsecond
      _ = _ := by simpa only [Category.assoc] using hthird.trans hfourth

  have k₄ := (toRightDerivedZero'_eq F M I).symm
  rw [e₀]
  exact finish_aux _ _ _ _ _ _ _ rfl ((I.toRightDerivedZero_eq F).trans
      (Category.assoc _ _ _).symm)
    (key_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k₁ k₂ k₃ k₄)

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The degree-zero representative is formed before passing to cohomology.
Only native cycle inclusion, homology projection and single-map coordinates are used. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]

private theorem singleCyclesHom_comp_homologyπ_eq (M : C) :
    singleCyclesHom F M ≫ HomologicalComplex.homologyπ
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor C 0).obj M)) 0 =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj M)).inv ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M)
          0 := by
  let K : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.singleFunctor C 0).obj M)
  let S : CochainComplex D ℤ := (CochainComplex.singleFunctor D 0).obj (F.obj M)
  let f : S ⟶ K :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M
  have hcycles :
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 (F.obj M)).inv ≫
          HomologicalComplex.cyclesMap f 0 = singleCyclesHom F M := by
    apply (cancel_mono (HomologicalComplex.iCycles K 0)).1
    have hf := HomologicalComplex.cyclesMap_i f 0
    rw [Category.assoc, hf]
    have hs : (HomologicalComplex.singleObjCyclesSelfIso (up ℤ) 0 (F.obj M)).inv ≫
        HomologicalComplex.iCycles S 0 =
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (F.obj M)).inv :=
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles (c := up ℤ) (j := 0) (A := F.obj M)
    rw [← Category.assoc, hs, singleCyclesHom_iCycles]
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj M)).inv ≫
        f.f 0 = F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Iso.inv_hom_id_assoc]
  have hπ : S.homologyπ 0 ≫ HomologicalComplex.homologyMap f 0 =
      HomologicalComplex.cyclesMap f 0 ≫ K.homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality f 0
  rw [← hcycles, Category.assoc, ← hπ,
    ← Category.assoc, HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Actual-unit normalization support. This is a private same-module proof draft;
all comparisons below are the existing single and quotient comparisons. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private def actualSingleDerivedUnit (n : ℤ) (M : C) :
    (DerivedCategory.Plus.singleFunctor D n).obj (F.obj M) ⟶
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj M) :=
  (mapSingleQhIso F n).inv.app M ≫
    F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C n).obj M) ≫
      F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) n).inv.app M)

private theorem singleUnitSourceIso_inv_app (n : ℤ) (M : C) :
    (singleUnitSourceIso F n).inv.app M =
      (singleHomologyIso (D := D) n).inv.app (F.obj M) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map ((mapSingleQhIso F n).inv.app M) := by
  simp only [singleUnitSourceIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_inv_app,
    Category.id_comp, Category.comp_id]

private theorem singleUnitTargetIso_hom_app (n : ℤ) (M : C) :
    (singleUnitTargetIso F n).hom.app M =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) n).inv.app M)) := by
  simp only [singleUnitTargetIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

private theorem singleUnit_app_closedForm (n : ℤ) (M : C) :
    (singleUnit F n).app M =
      (singleHomologyIso (D := D) n).inv.app (F.obj M) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (actualSingleDerivedUnit F n M) := by
  have hcomponent : (singleUnit F n).app M =
      (singleUnitSourceIso F n).inv.app M ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlusUnith.app
            ((HomotopyCategory.Plus.singleFunctor C n).obj M)) ≫
        (singleUnitTargetIso F n).hom.app M := by
    dsimp only [singleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
  refine hcomponent.trans ?_
  rw [singleUnitSourceIso_inv_app, singleUnitTargetIso_hom_app,
    actualSingleDerivedUnit]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The native derived-single comparison uses the same homology projection as
its cochain presentation. Private source-only normalization support. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

private theorem singleHomologyIso_hom_app_cochain (M : D) :
    (singleHomologyIso (D := D) 0).hom.app M =
      (DerivedCategory.homologyFunctorFactors D 0).hom.app
          ((CochainComplex.singleFunctor D 0).obj M) ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom := by
  simp only [singleHomologyIso, DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso,
    DerivedCategory.singleFunctorCompHomologyFunctorIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    HomologicalComplex.homologyFunctorSingleIso_hom_app]
  simp only [DerivedCategory.singleFunctorsPostcompQIso,
    CategoryTheory.Functor.mapIso_hom, Iso.refl_hom, NatTrans.id_app,
    CategoryTheory.Functor.map_id]
  dsimp only [CochainComplex.singleFunctor, Functor.comp_obj]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans rfl)

private theorem singleHomologyIso_inv_app_cochain (M : D) :
    (singleHomologyIso (D := D) 0).inv.app M =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).inv ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app
          ((CochainComplex.singleFunctor D 0).obj M) := by
  have he : (singleHomologyIso (D := D) 0).app M =
      (DerivedCategory.homologyFunctorFactors D 0).app
          ((CochainComplex.singleFunctor D 0).obj M) ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M :=
    Iso.ext (singleHomologyIso_hom_app_cochain M)
  exact congrArg Iso.inv he

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- These are the existing single-comparison components, read through the native
quotients. Private source-only support; no comparison is assumed. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private theorem nativeMapHomotopyFactors_inv_app (K : HomologicalComplex C (ComplexShape.up ℤ)) :
    (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K =
      𝟙 ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := rfl

private theorem mapHomotopySingleIso_inv_app_eq (M : C) :
    (mapHomotopySingleIso F 0).inv.app M =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M) := by
  simp only [mapHomotopySingleIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app]
  have hD : (HomotopyCategory.singleFunctorPostcompQuotientIso D 0).hom.app (F.obj M) =
      𝟙 ((HomotopyCategory.singleFunctor D 0).obj (F.obj M)) := rfl
  have hC : (HomotopyCategory.singleFunctorPostcompQuotientIso C 0).inv.app M =
      𝟙 ((HomotopyCategory.singleFunctor C 0).obj M) := rfl
  rw [hD, hC, nativeMapHomotopyFactors_inv_app F]
  have hmap := (F.mapHomotopyCategory (up ℤ)).map_id
    ((HomotopyCategory.singleFunctor C 0).obj M)
  have hfinish :
      (𝟙 ((HomotopyCategory.singleFunctor D 0).obj (F.obj M)) ≫
        𝟙 ((HomotopyCategory.quotient D (up ℤ)).obj
          ((HomologicalComplex.single D (up ℤ) 0).obj (F.obj M)))) ≫
        (HomotopyCategory.quotient D (up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).inv.app M) ≫
        (F.mapHomotopyCategory (up ℤ)).map (𝟙 ((HomotopyCategory.singleFunctor C 0).obj M)) =
      (HomotopyCategory.quotient D (up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).inv.app M) := by
    have hmid := congrArg (fun z =>
      (HomotopyCategory.quotient D (up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).inv.app M) ≫ z) hmap
    dsimp only [CochainComplex.singleFunctor, HomotopyCategory.singleFunctor,
      HomotopyCategory.singleFunctors, SingleFunctors.postcomp, Functor.comp_obj] at hmid ⊢
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      (hmid.trans (Category.comp_id _)))
  exact hfinish

private theorem ι_map_mapHomotopyPlusSingleIso_inv_app_eq (M : C) :
    (HomotopyCategory.Plus.ι D).map ((mapHomotopyPlusSingleIso F 0).inv.app M) =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M) := by
  rw [mapHomotopyPlusSingleIso, Functor.fullyFaithfulCancelRight_inv_app,
    Functor.map_preimage]
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, mapHomotopySingleIso_inv_app_eq,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
  have hD : (HomotopyCategory.Plus.singleFunctorCompιIso D 0).symm.inv.app (F.obj M) =
      𝟙 _ := rfl
  have hC : (Functor.isoWhiskerRight
      (HomotopyCategory.Plus.singleFunctorCompιIso C 0) (F.mapHomotopyCategory (up ℤ))).inv.app M =
      𝟙 _ := by
    have hsingle : (HomotopyCategory.Plus.singleFunctorCompιIso C 0).inv.app M = 𝟙 _ := rfl
    simp only [Functor.isoWhiskerRight_inv, whiskerRight_app, hsingle]
    exact (F.mapHomotopyCategory (up ℤ)).map_id _
  rw [hD, hC]
  have hComp : F.mapHomotopyCategoryPlusCompι.inv.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M) = 𝟙 _ := rfl
  rw [hComp]
  dsimp only [HomotopyCategory.Plus.singleFunctor, HomotopyCategory.Plus.singleFunctors,
    HomotopyCategory.singleFunctor, HomotopyCategory.singleFunctors, SingleFunctors.lift,
    SingleFunctors.postcomp, ObjectProperty.lift, Functor.comp_obj]
  simp only [CategoryTheory.Functor.map_id, Category.assoc, Category.id_comp, Category.comp_id]

private theorem mapSingleQhIso_inv_app_eq (M : C) :
    (mapSingleQhIso F 0).inv.app M =
      (singleQhIso (C := D) 0).hom.app (F.obj M) ≫
        DerivedCategory.Plus.Qh.map ((mapHomotopyPlusSingleIso F 0).inv.app M) := by
  simp only [mapSingleQhIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Source-written cochain/homotopy singleton unit join. Adapted from the exact
AxiomMath/Stacks SingleDegreeUnit calculation, Apache-2.0. Private draft. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private theorem singleQhIso_hom_app_singleCochain (M : C) :
    (singleQhIso (C := C) 0).hom.app M =
      (DerivedCategory.Plus.quotientCompQhIso C).inv.app
        ((singleCochainPlusFunctor (A := C)).obj M) := by
  let S := DerivedCategory.Plus.singleFunctor C 0
  let T := HomotopyCategory.Plus.singleFunctor C 0 ⋙ DerivedCategory.Plus.Qh
  let J := DerivedCategory.Plus.ι (C := C)
  let e : S ⋙ J ≅ T ⋙ J := DerivedCategory.singleFunctorIsoCompQh C 0
  have hcancel : (singleQhIso (C := C) 0).hom.app M =
      J.preimage (e.hom.app M) :=
    CategoryTheory.Functor.fullyFaithfulCancelRight_hom_app (F := S) (G := T) e M
  have hmap := congrArg J.map hcancel
  have hsingle : e.hom.app M =
      (DerivedCategory.quotientCompQhIso C).inv.app
        ((CochainComplex.singleFunctor C 0).obj M) := by
    change (DerivedCategory.quotientCompQhIso C).inv.app
      ((CochainComplex.singleFunctor C 0).obj M) ≫ 𝟙 _ = _
    exact Category.comp_id _
  apply J.map_injective
  exact hmap.trans ((J.map_preimage _).trans
    (hsingle.trans (ι_map_quotientCompQhIso_inv_app
      ((singleCochainPlusFunctor (A := C)).obj M)).symm))

private theorem singleQhIso_inv_app_singleCochain (M : C) :
    (singleQhIso (C := C) 0).inv.app M =
      (DerivedCategory.Plus.quotientCompQhIso C).hom.app
        ((singleCochainPlusFunctor (A := C)).obj M) := by
  have he : (singleQhIso (C := C) 0).app M =
      ((DerivedCategory.Plus.quotientCompQhIso C).app
        ((singleCochainPlusFunctor (A := C)).obj M)).symm :=
    Iso.ext (singleQhIso_hom_app_singleCochain M)
  exact congrArg Iso.inv he

private def singleMapPlus (M : C) :
    (singleCochainPlusFunctor (A := D)).obj (F.obj M) ⟶
      F.mapCochainComplexPlus.obj ((singleCochainPlusFunctor (A := C)).obj M) :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M)

private def singleCochainDerivedUnit (M : C) :
    (DerivedCategory.Plus.singleFunctor D 0).obj (F.obj M) ⟶
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj M) :=
  DerivedCategory.Plus.Q.map (singleMapPlus F M) ≫
    F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M)

private theorem singleCochainDerivedUnit_closedForm (M : C) :
    singleCochainDerivedUnit F M =
      (singleQhIso (C := D) 0).hom.app (F.obj M) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map
          (singleMapPlus F M)) ≫
        F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient C).obj
            ((singleCochainPlusFunctor (A := C)).obj M)) ≫
        F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) 0).inv.app M) := by
  have hnat := (DerivedCategory.Plus.quotientCompQhIso D).inv.naturality
    (singleMapPlus F M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat
  have hu := nativeCochainUnit_app F ((singleCochainPlusFunctor (A := C)).obj M)
  have hTarget : (singleQhIso (C := D) 0).hom.app (F.obj M) =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app
        ((singleCochainPlusFunctor (A := D)).obj (F.obj M)) := by
    let S := DerivedCategory.Plus.singleFunctor D 0
    let T := HomotopyCategory.Plus.singleFunctor D 0 ⋙ DerivedCategory.Plus.Qh
    let J := DerivedCategory.Plus.ι (C := D)
    let e : S ⋙ J ≅ T ⋙ J := DerivedCategory.singleFunctorIsoCompQh D 0
    have hcancel : (singleQhIso (C := D) 0).hom.app (F.obj M) =
        J.preimage (e.hom.app (F.obj M)) :=
      CategoryTheory.Functor.fullyFaithfulCancelRight_hom_app (F := S) (G := T) e (F.obj M)
    have hfull : e.hom.app (F.obj M) =
        (DerivedCategory.quotientCompQhIso D).inv.app
          ((CochainComplex.singleFunctor D 0).obj (F.obj M)) := by
      change (DerivedCategory.quotientCompQhIso D).inv.app
        ((CochainComplex.singleFunctor D 0).obj (F.obj M)) ≫ 𝟙 _ = _
      exact Category.comp_id _
    have hliteral : J.map
        ((DerivedCategory.Plus.quotientCompQhIso D).inv.app
          ((singleCochainPlusFunctor (A := D)).obj (F.obj M))) =
      (DerivedCategory.quotientCompQhIso D).inv.app
        ((CochainComplex.singleFunctor D 0).obj (F.obj M)) := rfl
    apply J.map_injective
    exact (congrArg J.map hcancel).trans
      ((J.map_preimage _).trans (hfull.trans hliteral.symm))

  refine Eq.trans (congrArg (fun z =>
    DerivedCategory.Plus.Q.map (singleMapPlus F M) ≫ z) hu) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun z => z ≫
    (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient C).obj ((singleCochainPlusFunctor (A := C)).obj M)) ≫
      F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.quotientCompQhIso C).hom.app
          ((singleCochainPlusFunctor (A := C)).obj M)))) hnat) ?_
  refine Eq.trans (congrArg (fun z => (z ≫ DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient D).map (singleMapPlus F M))) ≫
      (F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient C).obj ((singleCochainPlusFunctor (A := C)).obj M)) ≫
        F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.quotientCompQhIso C).hom.app
            ((singleCochainPlusFunctor (A := C)).obj M))))
    hTarget.symm) ?_
  refine Eq.trans (congrArg (fun z =>
      ((singleQhIso (C := D) 0).hom.app (F.obj M) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient D).map (singleMapPlus F M))) ≫
      (F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient C).obj ((singleCochainPlusFunctor (A := C)).obj M)) ≫
        F.rightDerivedFunctorPlus.map z))
    ((singleQhIso_inv_app_singleCochain M).symm)) ?_
  exact Category.assoc _ _ _

private theorem actualSingleDerivedUnit_eq_cochain (M : C) :
    actualSingleDerivedUnit F 0 M = singleCochainDerivedUnit F M := by
  have hmap : (mapHomotopyPlusSingleIso F 0).inv.app M =
      (HomotopyCategory.Plus.quotient D).map (singleMapPlus F M) := by
    apply (HomotopyCategory.Plus.ι D).map_injective
    exact (ι_map_mapHomotopyPlusSingleIso_inv_app_eq F M).trans (by rfl)
  have hm := congrArg
    (fun z : (F ⋙ HomotopyCategory.Plus.singleFunctor D 0).obj M ⟶
        (HomotopyCategory.Plus.singleFunctor C 0 ⋙ F.mapHomotopyCategoryPlus).obj M =>
      (singleQhIso (C := D) 0).hom.app (F.obj M) ≫ DerivedCategory.Plus.Qh.map z) hmap
  have hfirst := (mapSingleQhIso_inv_app_eq F M).trans hm
  have hunit := congrArg
    (fun z => z ≫
      (F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) 0).inv.app M))) hfirst
  have hclosed :
      ((singleQhIso (C := D) 0).hom.app (F.obj M) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map
          (singleMapPlus F M))) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
          F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) 0).inv.app M) =
      singleCochainDerivedUnit F M := by
    have h := (singleCochainDerivedUnit_closedForm F M).symm
    dsimp only [singleCochainPlusFunctor, HomotopyCategory.Plus.singleFunctor,
      HomotopyCategory.Plus.singleFunctors, HomotopyCategory.Plus.quotient,
      HomotopyCategory.singleFunctor, HomotopyCategory.singleFunctors,
      SingleFunctors.lift, SingleFunctors.postcomp, ObjectProperty.lift,
      CochainComplex.Plus.ι, CochainComplex.singleFunctor, Functor.comp_obj] at h ⊢
    simpa only [Category.assoc] using h

  exact hunit.trans hclosed

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The actual singleton unit is read on the independently constructed zero-degree
cycle through the native homology projection. Private same-module proof draft. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private theorem projection_join_aux {E : Type*} [Category* E]
    {a b c d e : E} (r : a ⟶ b) (s : b ⟶ c) (t : c ⟶ d)
    (w : d ⟶ e) (s' : b ⟶ d) (z : a ⟶ d)
    (h : s ≫ t = s') (h' : r ≫ s' = z) :
    (r ≫ s) ≫ t ≫ w = z ≫ w := by
  exact (Category.assoc (r ≫ s) t w).symm.trans
    ((congrArg (fun x => x ≫ w) (Category.assoc r s t)).trans
      ((congrArg (fun x => (r ≫ x) ≫ w) h).trans
        (congrArg (fun x => x ≫ w) h')))

private theorem singleUnit_app_projection (M : C) :
    (singleUnit F 0).app M =
      singleCyclesHom F M ≫ HomologicalComplex.homologyπ
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj M)) 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj M)) ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M)) := by
  let S := (CochainComplex.singleFunctor D 0).obj (F.obj M)
  let K := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.singleFunctor C 0).obj M)
  let f : S ⟶ K :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let a := (HomologicalComplex.singleObjHomologySelfIso
    (ComplexShape.up ℤ) 0 (F.obj M)).inv
  let η := F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M)
  let q := DerivedCategory.Plus.Q.map (singleMapPlus F M)
  have hn : (DerivedCategory.homologyFunctorFactors D 0).inv.app S ≫ H.map q =
      HomologicalComplex.homologyMap f 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app K :=
    (show HomologicalComplex.homologyMap f 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app K =
      (DerivedCategory.homologyFunctorFactors D 0).inv.app S ≫ H.map q from
        (DerivedCategory.homologyFunctorFactors D 0).inv.naturality f).symm
  have hs := singleUnit_app_closedForm F 0 M
  have hu := congrArg
    (fun z => (singleHomologyIso (D := D) 0).inv.app (F.obj M) ≫ H.map z)
    (actualSingleDerivedUnit_eq_cochain F M)
  have hmap := congrArg
    (fun z => (singleHomologyIso (D := D) 0).inv.app (F.obj M) ≫ z)
    (H.map_comp q η)
  have hi := congrArg (fun z => z ≫ (H.map q ≫ H.map η))
    (singleHomologyIso_inv_app_cochain (F.obj M))
  have hproj : a ≫ (HomologicalComplex.homologyMap f 0 ≫
      (DerivedCategory.homologyFunctorFactors D 0).inv.app K) =
      (singleCyclesHom F M ≫ HomologicalComplex.homologyπ K 0) ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app K :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ (DerivedCategory.homologyFunctorFactors D 0).inv.app K)
        (singleCyclesHom_comp_homologyπ_eq F M).symm)
  have hjoin := projection_join_aux a
    ((DerivedCategory.homologyFunctorFactors D 0).inv.app S) (H.map q) (H.map η)
    (HomologicalComplex.homologyMap f 0 ≫
      (DerivedCategory.homologyFunctorFactors D 0).inv.app K)
    ((singleCyclesHom F M ≫ HomologicalComplex.homologyπ K 0) ≫
      (DerivedCategory.homologyFunctorFactors D 0).inv.app K) hn hproj
  have hfinal :=
    (Category.assoc (singleCyclesHom F M ≫ HomologicalComplex.homologyπ K 0)
      ((DerivedCategory.homologyFunctorFactors D 0).inv.app K) (H.map η)).trans
      (Category.assoc (singleCyclesHom F M) (HomologicalComplex.homologyπ K 0)
        ((DerivedCategory.homologyFunctorFactors D 0).inv.app K ≫ H.map η))
  have hstart := (Category.assoc a
    ((DerivedCategory.homologyFunctorFactors D 0).inv.app S) (H.map q ≫ H.map η)).symm
  have htail : (a ≫ (DerivedCategory.homologyFunctorFactors D 0).inv.app S) ≫
        H.map q ≫ H.map η =
      singleCyclesHom F M ≫ K.homologyπ 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app K ≫ H.map η := by
    simpa only [Category.assoc] using hstart.trans (hjoin.trans hfinal)
  exact hs.trans (hu.trans (hmap.trans
    (hi.trans htail)))

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

namespace CategoryTheory.Functor
open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

namespace RightDerivedFunctorPlusSingle

/-- The degree-zero comparison with ordinary right-derived functors carries
the coefficient-normalized singleton unit to the ordinary derived unit. -/
theorem singleUnit_comp_rightDerivedIso_inv :
    singleUnit F 0 ≫
        (rightDerivedIso F 0).inv = F.toRightDerivedZero := by
  ext M
  have hc := rightDerivedIso_inv_app_eq F 0 M
  have hu := toRightDerivedZero_comp_computedComparison_inv F M
  have hp := singleUnit_app_projection F M
  have he : ((rightDerivedIso F 0).symm).app M =
      derivedPlusToStandardObj F M 0 := by
    apply Iso.ext
    change (rightDerivedIso F 0).inv.app M = _
    exact hc
  change (singleUnit F 0).app M ≫
      (rightDerivedIso F 0).inv.app M = F.toRightDerivedZero.app M
  have hu' : F.toRightDerivedZero.app M =
      (singleCyclesHom F M ≫ HomologicalComplex.homologyπ _ 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app _ ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M))) ≫
        (derivedPlusToStandardObj F M 0).hom :=
    (Iso.comp_inv_eq (derivedPlusToStandardObj F M 0)).1 hu
  have hehom : (rightDerivedIso F 0).inv.app M =
      (derivedPlusToStandardObj F M 0).hom := congrArg Iso.hom he
  exact (congrArg (fun z => (singleUnit F 0).app M ≫ z) hehom).trans
    ((congrArg (fun z => z ≫ (derivedPlusToStandardObj F M 0).hom) hp).trans hu'.symm)

end RightDerivedFunctorPlusSingle

end CategoryTheory.Functor
