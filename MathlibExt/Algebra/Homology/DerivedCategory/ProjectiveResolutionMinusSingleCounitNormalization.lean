/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleReaderUnit
public import MathlibExt.Algebra.Homology.Embedding.MapExtendInverseComponent

/-!
# Normalization of the bounded-above singleton counit

The cochain singleton counit and the ordinary degree-zero left-derived map
agree through the projective augmentation. The comparison uses extension
opcycles, the two singleton homology isomorphisms, and the augmentation's
degree-zero component.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- The coefficient-extension comparison on opcycles. -/
def coefficientExtendOpcyclesIso (p : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).opcycles (-(p : ℤ)) ≅
      ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).opcycles p :=
  (HomologicalComplex.opcyclesMapIso
    ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).app P.complex)
      (-(p : ℤ))).symm ≪≫
    ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).extendOpcyclesIso
      ComplexShape.embeddingDownNat (rfl : ComplexShape.embeddingDownNat.f p = -(p : ℤ))

/-- The homology comparison retains the inclusion into opcycles. -/
@[reassoc]
theorem coefficientExtendHomologyIso_hom_homologyι (p : ℕ) :
    (P.coefficientExtendHomologyIso F p).hom ≫
        ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).homologyι p =
      ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homologyι (-(p : ℤ)) ≫
        (P.coefficientExtendOpcyclesIso F p).hom := by
  let K := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  let e := ComplexShape.embeddingDownNat
  let u := (F.mapHomologicalComplexExtendIso e).app P.complex
  change (homologyMap u.inv (-(p : ℤ)) ≫ (K.extendHomologyIso e rfl).hom) ≫
      K.homologyι p =
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homologyι (-(p : ℤ)) ≫
      (opcyclesMap u.inv (-(p : ℤ)) ≫ (K.extendOpcyclesIso e rfl).hom)
  rw [Category.assoc, HomologicalComplex.extendHomologyIso_hom_homologyι,
    ← Category.assoc, HomologicalComplex.homologyι_naturality, Category.assoc]

/-- The opcycle comparison retains the actual coordinate projection of the extended resolution. -/
@[reassoc]
theorem coefficientExtendOpcyclesIso_projection (p : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).pOpcycles (-(p : ℤ)) ≫
        (P.coefficientExtendOpcyclesIso F p).hom =
      F.map (P.cochainComplexXIso (-(p : ℤ)) p rfl).hom ≫
        ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).pOpcycles p := by
  let K := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  let e := ComplexShape.embeddingDownNat
  let u := (F.mapHomologicalComplexExtendIso e).app P.complex
  change ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).pOpcycles (-(p : ℤ)) ≫
    (opcyclesMap u.inv (-(p : ℤ)) ≫ (K.extendOpcyclesIso e rfl).hom) = _
  rw [HomologicalComplex.p_opcyclesMap_assoc,
    HomologicalComplex.pOpcycles_extendOpcyclesIso_hom, ← Category.assoc,
    F.mapHomologicalComplexExtendIso_inv_app_f_comp]
  rfl

/-- Every differential in a coefficient-applied singleton is zero. -/
lemma mappedSingle_d (i j : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X)).d i j =
      0 := by
  change F.map (((CochainComplex.singleFunctor C 0).obj X).d i j) = 0
  rw [CochainComplex.singleFunctor_obj_d, Functor.map_zero]

/-- The mapped singleton's degree-zero homology is its coefficient object. -/
def mappedSingleHomologyZeroIso :
    ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X)).homology 0 ≅
      F.obj X :=
  let K := (F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X)
  K.isoHomologyι 0 1 rfl (mappedSingle_d (X := X) F 0 1) ≪≫
    (K.pOpcyclesIso (-1) 0 rfl (mappedSingle_d (X := X) F (-1) 0)).symm ≪≫
      F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X)

/-- The singleton chart retains the homology inclusion and inverse opcycle projection. -/
theorem mappedSingleHomologyZeroIso_hom :
    (mappedSingleHomologyZeroIso (X := X) F).hom =
      ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X)).homologyι 0 ≫
        (((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X)).pOpcyclesIso
          (-1) 0 rfl (mappedSingle_d (X := X) F (-1) 0)).inv ≫
            F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom := rfl

/-- The extension-and-opcycles readout is exactly the mapped cochain augmentation. -/
@[reassoc]
theorem actualSingleCounitReadout_eq_cochainAugmentation :
    P.actualSingleCounitReadout F =
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map P.π') 0 ≫
        (mappedSingleHomologyZeroIso (X := X) F).hom := by
  let K := (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex
  let N := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  let S := (F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X)
  let φ := (F.mapHomologicalComplex (.up ℤ)).map P.π'
  let q := S.pOpcyclesIso (-1) 0 rfl (mappedSingle_d (X := X) F (-1) 0)
  have hop : (P.coefficientExtendOpcyclesIso F 0).hom ≫ P.fromLeftDerivedZero' F =
      opcyclesMap φ 0 ≫ q.inv ≫ F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom := by
    apply (cancel_epi (K.pOpcycles 0)).1
    calc
      _ = F.map (P.cochainComplexXIso 0 0 rfl).hom ≫ F.map (P.π.f 0) := by
        rw [← Category.assoc, P.coefficientExtendOpcyclesIso_projection F 0, Category.assoc,
          ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']
      _ = φ.f 0 ≫ F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom := by
        change F.map (P.cochainComplexXIso 0 0 rfl).hom ≫ F.map (P.π.f 0) =
          F.map (P.π'.f 0) ≫ F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
        rw [P.π'_f_zero, Functor.map_comp, Functor.map_comp]
        simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
          Functor.map_id, Category.comp_id]
      _ = _ := by
        symm
        rw [HomologicalComplex.p_opcyclesMap_assoc]
        change φ.f 0 ≫ q.hom ≫ q.inv ≫
          F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom = _
        simp only [Category.assoc, q.hom_inv_id_assoc]
  rw [mappedSingleHomologyZeroIso_hom]
  change ((P.coefficientExtendHomologyIso F 0).hom ≫ N.homologyι 0) ≫
      P.fromLeftDerivedZero' F =
    homologyMap φ 0 ≫ S.homologyι 0 ≫ q.inv ≫
      F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
  rw [P.coefficientExtendHomologyIso_hom_homologyι F 0, Category.assoc, hop,
    HomologicalComplex.homologyι_naturality_assoc]

variable [EnoughProjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- The ordinary degree-zero reader and the bounded-above cochain singleton counit agree. -/
@[reassoc]
theorem minusSingleReaderIso_nativeCounit_eq_cochainCounit :
    (P.minusSingleReaderIso F 0).hom ≫ F.fromLeftDerivedZero.app X =
      minusSingleCohomologyCounit (X := X) F 0 ≫
        (mappedSingleHomologyZeroIso (X := X) F).hom := by
  rw [P.minusSingleReaderIso_nativeCounit F, P.actualSingleCounitReadout_eq_cochainAugmentation F,
    ← Category.assoc, P.minusSingleModelCohomologyIso_augmentation F 0]

/-- The right-exact singleton self comparison is normalized by the actual cochain counit. -/
theorem minusSingleZeroIsoSelf_eq_cochainCounit [PreservesFiniteColimits F] :
    (P.minusSingleZeroIsoSelf F).hom =
      minusSingleCohomologyCounit (X := X) F 0 ≫
        (mappedSingleHomologyZeroIso (X := X) F).hom := by
  change (P.minusSingleReaderIso F 0).hom ≫ F.fromLeftDerivedZero.app X = _
  exact P.minusSingleReaderIso_nativeCounit_eq_cochainCounit F

end CategoryTheory.ProjectiveResolution
