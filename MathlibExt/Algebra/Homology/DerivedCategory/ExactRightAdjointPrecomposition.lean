/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Homotopy.ExactRightAdjointKInjective
public import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitudeGrothendieck
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedCochainHomotopyNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Unbounded right derivation under an exact right-adjoint source change

An additive exact V:D→C gives the canonical comparison R(V⋙F)→Vᴰ⋙RF,
using native rightDerivedDesc and the original native cochain units. The
comparison preserves those units and every additive coefficient map F→G.

If V is right adjoint to an additive left-exact U, the left adjoint is exact
and V preserves K-injective complexes. The comparison is then an isomorphism,
computed on the actual Grothendieck K-injective resolutions. No resolution,
right-derived model, unit or output isomorphism is supplied by a caller.
All category, morphism and derived universes are independent; inputs may be
unbounded in both directions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC gC uD vD wD gD uE vE wE

namespace CategoryTheory.Functor

private theorem isIso_nativeCochainUnit
    {A : Type uC} [Category.{vC} A] [Abelian A]
    [IsGrothendieckAbelian.{gC} A] [HasDerivedCategory.{wC} A]
    {B : Type uE} [Category.{vE} B] [Abelian B] [HasDerivedCategory.{wE} B]
    (H : A ⥤ B) [H.Additive] (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso (H.rightDerivedFunctorCochainUnit.app I) := by
  let u := H.rightDerivedFunctorCochainUnit.app I
  let c := H.rightDerivedFunctorCochainHomotopyIso.app (DerivedCategory.Q.obj I)
  letI : IsIso (u ≫ c.hom) :=
    H.isIso_rightDerivedFunctorCochainUnit_comp_homotopyIso_of_isKInjective I
  let e := asIso (u ≫ c.hom) ≪≫ c.symm
  have he : e.hom = u := by
    change (u ≫ c.hom) ≫ c.inv = u
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← he]
  infer_instance

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{gC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [IsGrothendieckAbelian.{gD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (V : D ⥤ C) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (F : C ⥤ E) [F.Additive]

/-- The original F-unit, evaluated after exact source change V, is transported
by the native V/localization comparison into Vᴰ⋙RF. -/
def rightDerivedCochainPrecompositionUnit :
    (V ⋙ F).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ (V.mapDerivedCategory ⋙ F.rightDerivedFunctorCochain) :=
  (isoWhiskerRight (mapHomologicalComplexCompIso (Iso.refl (V ⋙ F)) (.up ℤ)).symm
    DerivedCategory.Q).hom ≫
  (associator (V.mapHomologicalComplex (.up ℤ)) (F.mapHomologicalComplex (.up ℤ))
    DerivedCategory.Q).hom ≫
  whiskerLeft (V.mapHomologicalComplex (.up ℤ)) F.rightDerivedFunctorCochainUnit ≫
  (associator (V.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
    F.rightDerivedFunctorCochain).inv ≫
  whiskerRight V.mapDerivedCategoryFactors.inv F.rightDerivedFunctorCochain ≫
  (associator DerivedCategory.Q V.mapDerivedCategory F.rightDerivedFunctorCochain).hom

/-- The component retains the native F-unit and the original localization factor. -/
theorem rightDerivedCochainPrecompositionUnit_app (K : CochainComplex D ℤ) :
    (rightDerivedCochainPrecompositionUnit V F).app K =
      F.rightDerivedFunctorCochainUnit.app ((V.mapHomologicalComplex (.up ℤ)).obj K) ≫
        F.rightDerivedFunctorCochain.map (V.mapDerivedCategoryFactors.inv.app K) := by
  have hc : (mapHomologicalComplexCompIso (Iso.refl (V ⋙ F)) (.up ℤ)).inv.app K = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  simp only [rightDerivedCochainPrecompositionUnit, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, whiskerLeft_app, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, hc, Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- Native rightDerivedDesc gives the canonical unbounded source comparison.
No second general natural-transformation descent factory is introduced. -/
def rightDerivedCochainPrecomposition :
    (V ⋙ F).rightDerivedFunctorCochain ⟶ V.mapDerivedCategory ⋙ F.rightDerivedFunctorCochain :=
  (V ⋙ F).rightDerivedFunctorCochain.rightDerivedDesc
    (V ⋙ F).rightDerivedFunctorCochainUnit (HomologicalComplex.quasiIso D (.up ℤ))
    (V.mapDerivedCategory ⋙ F.rightDerivedFunctorCochain)
    (rightDerivedCochainPrecompositionUnit V F)

/-- The comparison factors the same original native cochain unit. -/
theorem rightDerivedCochainPrecomposition_unit :
    (V ⋙ F).rightDerivedFunctorCochainUnit ≫
      whiskerLeft DerivedCategory.Q (rightDerivedCochainPrecomposition V F) =
        rightDerivedCochainPrecompositionUnit V F :=
  (V ⋙ F).rightDerivedFunctorCochain.rightDerived_fac
    (V ⋙ F).rightDerivedFunctorCochainUnit (HomologicalComplex.quasiIso D (.up ℤ)) _ _

/-- The original unit equation holds at every unbounded input complex. -/
theorem rightDerivedCochainPrecomposition_unit_app (K : CochainComplex D ℤ) :
    (V ⋙ F).rightDerivedFunctorCochainUnit.app K ≫
      (rightDerivedCochainPrecomposition V F).app (DerivedCategory.Q.obj K) =
        F.rightDerivedFunctorCochainUnit.app ((V.mapHomologicalComplex (.up ℤ)).obj K) ≫
          F.rightDerivedFunctorCochain.map (V.mapDerivedCategoryFactors.inv.app K) := by
  have h := NatTrans.congr_app (rightDerivedCochainPrecomposition_unit V F) K
  exact h.trans (rightDerivedCochainPrecompositionUnit_app V F K)

section Coefficients

variable {F} {G : C ⥤ E} [G.Additive]

/-- Arbitrary additive coefficient transformations preserve the original comparison-unit data. -/
theorem rightDerivedCochainPrecompositionUnit_coefficient (α : F ⟶ G) :
    rightDerivedCochainPrecompositionUnit V F ≫
        whiskerLeft DerivedCategory.Q
          (whiskerLeft V.mapDerivedCategory α.rightDerivedFunctorCochain) =
      whiskerRight ((whiskerLeft V α).mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
        rightDerivedCochainPrecompositionUnit V G := by
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    rightDerivedCochainPrecompositionUnit_app]
  let X := (V.mapHomologicalComplex (.up ℤ)).obj K
  let δ := V.mapDerivedCategoryFactors.inv.app K
  have hu := NatTrans.congr_app α.rightDerivedFunctorCochain_fac X
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at hu
  have hn := α.rightDerivedFunctorCochain.naturality δ
  change (F.rightDerivedFunctorCochainUnit.app X ≫ F.rightDerivedFunctorCochain.map δ) ≫
      α.rightDerivedFunctorCochain.app (V.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
    DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app X) ≫
      (G.rightDerivedFunctorCochainUnit.app X ≫ G.rightDerivedFunctorCochain.map δ)
  rw [Category.assoc, hn, ← Category.assoc, hu, Category.assoc]

/-- The native derived coefficient maps commute with the canonical unbounded comparison. -/
theorem rightDerivedCochainPrecomposition_coefficient (α : F ⟶ G) :
    (whiskerLeft V α).rightDerivedFunctorCochain ≫
        rightDerivedCochainPrecomposition V G =
      rightDerivedCochainPrecomposition V F ≫
        whiskerLeft V.mapDerivedCategory α.rightDerivedFunctorCochain := by
  apply rightDerived_ext (V ⋙ F).rightDerivedFunctorCochain
    (V ⋙ F).rightDerivedFunctorCochainUnit (HomologicalComplex.quasiIso D (.up ℤ))
    (V.mapDerivedCategory ⋙ G.rightDerivedFunctorCochain)
  calc
    (V ⋙ F).rightDerivedFunctorCochainUnit ≫ whiskerLeft DerivedCategory.Q
        ((whiskerLeft V α).rightDerivedFunctorCochain ≫
          rightDerivedCochainPrecomposition V G) =
      whiskerRight ((whiskerLeft V α).mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
        (V ⋙ G).rightDerivedFunctorCochainUnit ≫
          whiskerLeft DerivedCategory.Q (rightDerivedCochainPrecomposition V G) := by
        rw [whiskerLeft_comp, ← Category.assoc,
          (whiskerLeft V α).rightDerivedFunctorCochain_fac, Category.assoc]
    _ = whiskerRight ((whiskerLeft V α).mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
        rightDerivedCochainPrecompositionUnit V G := by
        exact congrArg
          (fun z => whiskerRight ((whiskerLeft V α).mapHomologicalComplex (.up ℤ))
            DerivedCategory.Q ≫ z)
          (rightDerivedCochainPrecomposition_unit V G)
    _ = rightDerivedCochainPrecompositionUnit V F ≫ whiskerLeft DerivedCategory.Q
        (whiskerLeft V.mapDerivedCategory α.rightDerivedFunctorCochain) :=
      (rightDerivedCochainPrecompositionUnit_coefficient V α).symm
    _ = (V ⋙ F).rightDerivedFunctorCochainUnit ≫ whiskerLeft DerivedCategory.Q
        (rightDerivedCochainPrecomposition V F ≫
          whiskerLeft V.mapDerivedCategory α.rightDerivedFunctorCochain) := by
        have h := congrArg
          (fun z => z ≫ whiskerLeft DerivedCategory.Q
            (whiskerLeft V.mapDerivedCategory α.rightDerivedFunctorCochain))
          (rightDerivedCochainPrecomposition_unit V F)
        simpa only [whiskerLeft_comp, Category.assoc] using h.symm

end Coefficients

section ExactLeftAdjoint

variable {U : C ⥤ D} [U.Additive] (adj : U ⊣ V) [PreservesFiniteLimits U]

private theorem isIso_precomposition_at_KInjective
    (I : CochainComplex D ℤ) [I.IsKInjective] :
    IsIso ((rightDerivedCochainPrecomposition V F).app (DerivedCategory.Q.obj I)) := by
  letI : ((V.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective :=
    adj.isKInjective_mapCochainComplex I
  let u := (V ⋙ F).rightDerivedFunctorCochainUnit.app I
  let v := (rightDerivedCochainPrecompositionUnit V F).app I
  letI : IsIso u := isIso_nativeCochainUnit (V ⋙ F) I
  letI : IsIso v := by
    dsimp only [v]
    rw [rightDerivedCochainPrecompositionUnit_app]
    letI := isIso_nativeCochainUnit F ((V.mapHomologicalComplex (.up ℤ)).obj I)
    infer_instance
  let e := (asIso u).symm ≪≫ asIso v
  have hfac : u ≫ (rightDerivedCochainPrecomposition V F).app
      (DerivedCategory.Q.obj I) = v := by
    exact NatTrans.congr_app (rightDerivedCochainPrecomposition_unit V F) I
  have he : e.hom = (rightDerivedCochainPrecomposition V F).app
      (DerivedCategory.Q.obj I) := by
    change (asIso u).inv ≫ v = _
    rw [← hfac, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← he]
  infer_instance

private theorem isIso_precomposition_Q_obj (K : CochainComplex D ℤ) :
    IsIso ((rightDerivedCochainPrecomposition V F).app (DerivedCategory.Q.obj K)) := by
  let I := (CochainComplex.kInjectiveResolutionFunctor D).obj K
  let q := (CochainComplex.kInjectiveResolutionInclusion D).app K
  letI : I.IsKInjective := by dsimp only [I]; infer_instance
  letI : QuasiIso q := by dsimp only [q]; infer_instance
  let ξ := rightDerivedCochainPrecomposition V F
  let S := (V ⋙ F).rightDerivedFunctorCochain
  let T := V.mapDerivedCategory ⋙ F.rightDerivedFunctorCochain
  let eq := asIso (DerivedCategory.Q.map q)
  letI : IsIso (ξ.app (DerivedCategory.Q.obj I)) :=
    isIso_precomposition_at_KInjective V F adj I
  let e := S.mapIso eq ≪≫ asIso (ξ.app (DerivedCategory.Q.obj I)) ≪≫ (T.mapIso eq).symm
  have he : e.hom = ξ.app (DerivedCategory.Q.obj K) := by
    apply (cancel_mono (T.mapIso eq).hom).1
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact ξ.naturality eq.hom
  rw [← he]
  infer_instance

private theorem isIso_precomposition_app (X : DerivedCategory D) :
    IsIso ((rightDerivedCochainPrecomposition V F).app X) := by
  let Q : CochainComplex D ℤ ⥤ DerivedCategory D := DerivedCategory.Q
  let K := Q.objPreimage X
  let eq := Q.objObjPreimageIso X
  let ξ := rightDerivedCochainPrecomposition V F
  let S := (V ⋙ F).rightDerivedFunctorCochain
  let T := V.mapDerivedCategory ⋙ F.rightDerivedFunctorCochain
  letI : IsIso (ξ.app (Q.obj K)) := isIso_precomposition_Q_obj V F adj K
  let e := (S.mapIso eq).symm ≪≫ asIso (ξ.app (Q.obj K)) ≪≫ T.mapIso eq
  have he : e.hom = ξ.app X := by
    apply (cancel_epi (S.mapIso eq).hom).1
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Category.id_comp]
    exact (ξ.naturality eq.hom).symm
  rw [← he]
  infer_instance

/-- An exact right adjoint with exact left adjoint gives a computed unbounded
precomposition isomorphism whose forward map is the canonical native descent. -/
def rightDerivedCochainPrecompositionIso :
    (V ⋙ F).rightDerivedFunctorCochain ≅ V.mapDerivedCategory ⋙ F.rightDerivedFunctorCochain :=
  NatIso.ofComponents
    (fun X => by
      letI := isIso_precomposition_app V F adj X
      exact asIso ((rightDerivedCochainPrecomposition V F).app X))
    (by intro X Y f; exact (rightDerivedCochainPrecomposition V F).naturality f)

/-- The isomorphism uses the original canonical comparison as its forward map. -/
theorem rightDerivedCochainPrecompositionIso_hom :
    (rightDerivedCochainPrecompositionIso V F adj).hom = rightDerivedCochainPrecomposition V F := by
  apply NatTrans.ext
  funext X
  rfl

/-- The computed isomorphism preserves the same original native cochain unit. -/
theorem rightDerivedCochainPrecompositionIso_unit :
    (V ⋙ F).rightDerivedFunctorCochainUnit ≫ whiskerLeft DerivedCategory.Q
        (rightDerivedCochainPrecompositionIso V F adj).hom =
      rightDerivedCochainPrecompositionUnit V F := by
  rw [rightDerivedCochainPrecompositionIso_hom]
  exact rightDerivedCochainPrecomposition_unit V F

/-- Arbitrary additive coefficient transformations preserve the computed isomorphism. -/
theorem rightDerivedCochainPrecompositionIso_coefficient
    {G : C ⥤ E} [G.Additive] (α : F ⟶ G) :
    (whiskerLeft V α).rightDerivedFunctorCochain ≫
        (rightDerivedCochainPrecompositionIso V G adj).hom =
      (rightDerivedCochainPrecompositionIso V F adj).hom ≫
        whiskerLeft V.mapDerivedCategory α.rightDerivedFunctorCochain := by
  rw [rightDerivedCochainPrecompositionIso_hom, rightDerivedCochainPrecompositionIso_hom]
  exact rightDerivedCochainPrecomposition_coefficient V α

end ExactLeftAdjoint

end CategoryTheory.Functor
