/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPullback
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Tactic.NormNum

/-!
# Rational coefficients through right-derived pullback

The map multiplies by three on the rational module in degree zero.
Its cycle and homology class are formed before either derived unit. The
reader uses the identity coefficient and exact-functor factorization
isomorphisms; it does not use the comparison being tested. Multiplication
by two gives two naturality routes, both with value six.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace MathlibExtTest.RightDerivedFunctorPullback

private abbrev C := ModuleCat.{0} ℚ
private abbrev M : C := ModuleCat.of ℚ ℚ
private abbrev I : C ⥤ C := 𝟭 C
private instance derivedC : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
private abbrev c := ComplexShape.up ℤ
private abbrev S := HomologicalComplex.single C c (0 : ℤ)
private abbrev K : CochainComplex C ℤ := S.obj M
private abbrev IK := (I.mapHomologicalComplex c).obj K
private abbrev Q := HomotopyCategory.quotient C c
private abbrev Kh := Q.obj K
private abbrev RF := I.mapDerivedCategory
private abbrev η := I.mapDerivedCategoryFactorsh.inv
private abbrev H₀ := DerivedCategory.homologyFunctor C 0
private abbrev Hraw := HomologicalComplex.homologyFunctor C c 0
private abbrev inputObject := DerivedCategory.Qh.obj (Q.obj IK)
private abbrev outputObject := RF.obj (RF.obj (DerivedCategory.Qh.obj Kh))

private def rawCycle : K.cycles 0 :=
  (HomologicalComplex.singleObjCyclesSelfIso c (0 : ℤ) M).inv.hom (1 : ℚ)

private def rawClass : K.homology 0 := (K.homologyπ 0).hom rawCycle

private theorem raw_class_reader :
    (HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) M).hom.hom rawClass =
      (1 : ℚ) := by
  have h : (HomologicalComplex.singleObjCyclesSelfIso c (0 : ℤ) M).inv ≫
      K.homologyπ 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) M).hom = 𝟙 M := by
    simp only [K, HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc,
      Iso.inv_hom_id]
  have hv := congrArg (fun f : M ⟶ M => f.hom (1 : ℚ)) h
  simpa only [rawClass, rawCycle, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using hv

private def toRawIso : H₀.obj inputObject ≅ K.homology 0 :=
  H₀.mapIso ((DerivedCategory.quotientCompQhIso C).app IK) ≪≫
    ((DerivedCategory.homologyFunctorFactors C 0).app IK ≪≫
      Hraw.mapIso ((mapHomologicalComplexIdIso C c).app K))

private def inputChart : H₀.obj inputObject ≅ M :=
  toRawIso ≪≫ HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) M

private def inputClass : H₀.obj inputObject := toRawIso.inv.hom rawClass

private theorem input_reader : inputChart.hom.hom inputClass = (1 : ℚ) := by
  have h : toRawIso.inv ≫ inputChart.hom =
      (HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) M).hom := by
    dsimp only [inputChart]
    rw [Iso.trans_hom, ← Category.assoc, toRawIso.inv_hom_id, Category.id_comp]
  change (toRawIso.inv ≫ inputChart.hom).hom rawClass = (1 : ℚ)
  rw [h]
  exact raw_class_reader

private instance actualRightDerived :
    RF.IsRightDerivedFunctor η (HomotopyCategory.quasiIso C c) :=
  isRightDerivedFunctor_of_inverts (HomotopyCategory.quasiIso C c)
    RF I.mapDerivedCategoryFactorsh

private def rawIdentity : I ⟶ I ⋙ I := I.rightUnitor.inv
private def rawCoefficient : I ⟶ I ⋙ I := (3 : ℤ) • rawIdentity

private def rawMap (τ : I ⟶ I ⋙ I) :
    IK ⟶ (I.mapHomologicalComplex c).obj IK :=
  (τ.mapHomologicalComplex c).app K ≫
    (mapHomologicalComplexCompIso (Iso.refl (I ⋙ I)) c).inv.app K

private def rawIdentityIso : IK ≅ (I.mapHomologicalComplex c).obj IK :=
  (NatIso.mapHomologicalComplex I.rightUnitor.symm c).app K ≪≫
    (mapHomologicalComplexCompIso (Iso.refl (I ⋙ I)) c).symm.app K

private theorem raw_three : rawMap rawCoefficient = (3 : ℤ) • rawMap rawIdentity := by
  have h : (rawCoefficient.mapHomologicalComplex c).app K =
      (3 : ℤ) • (rawIdentity.mapHomologicalComplex c).app K := by
    ext n
    rfl
  change (rawCoefficient.mapHomologicalComplex c).app K ≫ _ =
    (3 : ℤ) • ((rawIdentity.mapHomologicalComplex c).app K ≫ _)
  rw [h, Preadditive.zsmul_comp]

private theorem homotopy_raw (τ : I ⟶ I ⋙ I) :
    (τ.mapHomotopyCategory c ≫
        (mapHomotopyCategoryCompIso (Iso.refl (I ⋙ I)) c).inv).app Kh =
      Q.map (rawMap τ) := by
  change Q.map ((τ.mapHomologicalComplex c).app K) ≫
      Q.map ((mapHomologicalComplexCompIso (Iso.refl (I ⋙ I)) c).inv.app K) =
    Q.map ((τ.mapHomologicalComplex c).app K ≫
      (mapHomologicalComplexCompIso (Iso.refl (I ⋙ I)) c).inv.app K)
  exact (Q.map_comp _ _).symm

private def unitAt (τ : I ⟶ I ⋙ I) : inputObject ⟶ outputObject :=
  (exactDerivedDescUnit I I I RF η τ).app Kh

/-- All factors are independently formed isomorphisms at the identity
coefficient. This chart is fixed before the nonidentity comparison. -/
private def baselineIso : inputObject ≅ outputObject :=
  DerivedCategory.Qh.mapIso (Q.mapIso rawIdentityIso) ≪≫
    ((I.mapDerivedCategoryFactorsh).symm.app ((I.mapHomotopyCategory c).obj Kh) ≪≫
      RF.mapIso ((I.mapDerivedCategoryFactorsh).symm.app Kh))

private theorem unit_identity : unitAt rawIdentity = baselineIso.hom := by
  dsimp only [unitAt]
  rw [exactDerivedDescUnit_app, homotopy_raw]
  rfl

private theorem unit_three : unitAt rawCoefficient = (3 : ℤ) • baselineIso.hom := by
  have h : unitAt rawCoefficient = (3 : ℤ) • unitAt rawIdentity := by
    dsimp only [unitAt]
    rw [exactDerivedDescUnit_app,
      exactDerivedDescUnit_app, homotopy_raw, homotopy_raw, raw_three]
    simp only [Functor.map_zsmul, Preadditive.zsmul_comp]
  exact h.trans (congrArg (fun f => (3 : ℤ) • f) unit_identity)

private def outputChart : H₀.obj outputObject ≅ M :=
  H₀.mapIso baselineIso.symm ≪≫ inputChart

private def comparison : RF ⟶ RF ⋙ RF :=
  exactDerivedDesc I I I RF η RF η rawCoefficient

private def throughClass : H₀.obj outputObject :=
  (H₀.map (η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh))).hom inputClass

private theorem actual_unit_path :
    η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh) =
      (3 : ℤ) • baselineIso.hom := by
  have h := NatTrans.congr_app
    (exactDerivedDesc_fac I I I RF η RF η rawCoefficient) Kh
  change η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh) =
    unitAt rawCoefficient at h
  exact h.trans unit_three

private theorem through_value : outputChart.hom.hom throughClass = (3 : ℚ) := by
  have h₁ : H₀.map baselineIso.hom ≫ outputChart.hom = inputChart.hom := by
    dsimp only [outputChart]
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      ← Category.assoc, ← H₀.map_comp, baselineIso.hom_inv_id,
      H₀.map_id inputObject]
    exact Category.id_comp inputChart.hom
  have h : H₀.map (η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh)) ≫
      outputChart.hom = (3 : ℤ) • inputChart.hom := by
    rw [actual_unit_path, Functor.map_zsmul, Preadditive.zsmul_comp, h₁]
  change (H₀.map (η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh)) ≫
    outputChart.hom).hom inputClass = (3 : ℚ)
  rw [h]
  change (3 : ℤ) • inputChart.hom.hom inputClass = (3 : ℚ)
  rw [input_reader]
  norm_num

private def coefficientTwo : K ⟶ K := (2 : ℤ) • (𝟙 K)
private def inputMapTwo : inputObject ⟶ inputObject :=
  (I.mapHomotopyCategory c ⋙ DerivedCategory.Qh).map (Q.map coefficientTwo)
private def derivedMapTwo := DerivedCategory.Qh.map (Q.map coefficientTwo)

private theorem input_map_two : inputMapTwo = (2 : ℤ) • 𝟙 inputObject := by
  change DerivedCategory.Qh.map
      ((I.mapHomotopyCategory (ComplexShape.up ℤ)).map (Q.map ((2 : ℤ) • 𝟙 K))) =
    (2 : ℤ) • 𝟙 inputObject
  rw [Functor.mapHomotopyCategory_map, Functor.map_zsmul,
    (I.mapHomologicalComplex c).map_id K, Functor.map_zsmul, Q.map_id IK,
    Functor.map_zsmul, DerivedCategory.Qh.map_id (Q.obj IK)]

private theorem actual_naturality :
    inputMapTwo ≫ η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh) =
      η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh) ≫
        (RF ⋙ RF).map derivedMapTwo := by
  have hη := η.naturality (Q.map coefficientTwo)
  have hη' : inputMapTwo ≫ η.app Kh = η.app Kh ≫ RF.map derivedMapTwo := by
    change (I.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map
        (Q.map coefficientTwo) ≫ η.app (Q.obj K) =
      η.app (Q.obj K) ≫ (DerivedCategory.Qh ⋙ RF).map (Q.map coefficientTwo)
    exact hη
  have hδ := comparison.naturality derivedMapTwo
  calc
    _ = η.app Kh ≫ RF.map derivedMapTwo ≫
        comparison.app (DerivedCategory.Qh.obj Kh) := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ comparison.app (DerivedCategory.Qh.obj Kh)) hη'
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun f => η.app Kh ≫ f) hδ

private def sourceTwoRoute : H₀.obj outputObject :=
  (H₀.map (inputMapTwo ≫ η.app Kh ≫
    comparison.app (DerivedCategory.Qh.obj Kh))).hom inputClass

private def targetTwoRoute : H₀.obj outputObject :=
  (H₀.map (η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh) ≫
    (RF ⋙ RF).map derivedMapTwo)).hom inputClass

private theorem source_two_value : outputChart.hom.hom sourceTwoRoute = (6 : ℚ) := by
  have h : inputMapTwo ≫ η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh) =
      (2 : ℤ) • (η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh)) := by
    rw [input_map_two, Preadditive.zsmul_comp, Category.id_comp]
  change (H₀.map (inputMapTwo ≫ η.app Kh ≫
    comparison.app (DerivedCategory.Qh.obj Kh)) ≫ outputChart.hom).hom inputClass =
      (6 : ℚ)
  rw [h, Functor.map_zsmul, Preadditive.zsmul_comp]
  change (2 : ℤ) • outputChart.hom.hom throughClass = (6 : ℚ)
  rw [through_value]
  norm_num

example : rawMap rawCoefficient = (3 : ℤ) • rawMap rawIdentity := raw_three

example : rawCoefficient ≠ rawIdentity := by
  intro h
  have hv := congrArg (fun τ : I ⟶ I ⋙ I => (τ.app M).hom (1 : ℚ)) h
  change (3 : ℤ) • (1 : ℚ) = (1 : ℚ) at hv
  norm_num at hv

example :
    (HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) M).hom.hom rawClass =
      (1 : ℚ) := raw_class_reader

example : inputChart.hom.hom inputClass = (1 : ℚ) := input_reader

example : outputChart.hom.hom throughClass = (3 : ℚ) := through_value

example : throughClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x => outputChart.hom.hom x) h
  rw [through_value, map_zero] at hv
  norm_num at hv

example : outputChart.hom.hom sourceTwoRoute = (6 : ℚ) := source_two_value

example : outputChart.hom.hom targetTwoRoute = (6 : ℚ) := by
  change outputChart.hom.hom
    ((H₀.map (η.app Kh ≫ comparison.app (DerivedCategory.Qh.obj Kh) ≫
      (RF ⋙ RF).map derivedMapTwo)).hom inputClass) = (6 : ℚ)
  rw [← actual_naturality]
  exact source_two_value

example : sourceTwoRoute = targetTwoRoute := by
  dsimp only [sourceTwoRoute, targetTwoRoute]
  rw [actual_naturality]

end MathlibExtTest.RightDerivedFunctorPullback

universe uC vC uD vD uE vE wC wD wE

example {C : Type uC} {D : Type uD} {E : Type uE}
    [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
    [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
    [HasDerivedCategory.{wE} E]
    (F : C ⥤ E) [F.Additive] (G : C ⥤ D) [G.Additive]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (H : D ⥤ E) [H.Additive]
    (RH : DerivedCategory D ⥤ DerivedCategory E)
    (ηH : H.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RH)
    (RF : DerivedCategory C ⥤ DerivedCategory E)
    (ηF : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor ηF (HomotopyCategory.quasiIso C (.up ℤ))]
    (τ : F ⟶ G ⋙ H) (K : HomotopyCategory C (.up ℤ)) :
    ηF.app K ≫ (exactDerivedDesc F G H RH ηH RF ηF τ).app
        (DerivedCategory.Qh.obj K) =
      (exactDerivedDescUnit F G H RH ηH τ).app K :=
  NatTrans.congr_app (exactDerivedDesc_fac F G H RH ηH RF ηF τ) K

@[expose] public noncomputable section

universe uC vC uD vD uE vE wC wD wE

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wE} E]
  (F : C ⥤ E) [F.Additive] (G : C ⥤ D) [G.Additive]
  [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
  (H : D ⥤ E) [H.Additive]
  (RH : DerivedCategory D ⥤ DerivedCategory E)
  (ηH : H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RH)
  (RF : DerivedCategory C ⥤ DerivedCategory E)
  (ηF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- For a morphism `f : K ⟶ K′` of derived objects, the comparison
commutes with `RF.map f` and `(G.mapDerivedCategory ⋙ RH).map f`. -/
@[reassoc]
theorem exactDerivedDesc_naturality (τ : F ⟶ G ⋙ H)
    {K K' : DerivedCategory C} (f : K ⟶ K') :
    RF.map f ≫ (exactDerivedDesc F G H RH ηH RF ηF τ).app K' =
      (exactDerivedDesc F G H RH ηH RF ηF τ).app K ≫
        (G.mapDerivedCategory ⋙ RH).map f :=
  (exactDerivedDesc F G H RH ηH RF ηF τ).naturality f

end CategoryTheory.Functor
