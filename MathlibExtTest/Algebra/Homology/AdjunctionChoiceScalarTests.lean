/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedAdjunctionChoice
public import MathlibExt.CategoryTheory.Comonad.AdjunctionChoiceCoalgebra
public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracy
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.NormNum

/-!
# Independent adjunction units and counits on the nonsplit polynomial residue module

Over F₅[X], the residue module F₅ is nonprojective and its augmentation is nonsplit.
The second native adjunction is supplied directly with unit twice the original and counit
three times the original. Their triangle laws use 2·3=1 in F₅. Native uniqueness computes
the left comparison; its actual bar map has values two in degree0 and four in degree1.
The normalized source and target units are independently formed before the comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial TensorProduct

namespace AdjunctionChoiceScalarTests

private abbrev k := ZMod 5
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} k
private abbrev M : C := ModuleCat.of R k
private abbrev Z : C := ModuleCat.of R R
private def m : M := 1
private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev E : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev a : E ⊣ F := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)

private theorem six_k : (6 : k) = 1 := by decide
private theorem six_R : (6 : R) = 1 := by
  simpa only [map_ofNat, map_one] using congrArg (Polynomial.C : k →+* R) six_k
private theorem six_hom_C {V W : C} (f : V ⟶ W) : (6 : ℕ) • f = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (6 : ℕ) • f.hom x = f.hom x
  rw [← Nat.cast_smul_eq_nsmul R, six_R, one_smul]
private theorem six_hom_D {V W : D} (f : V ⟶ W) : (6 : ℕ) • f = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (6 : ℕ) • f.hom x = f.hom x
  rw [← Nat.cast_smul_eq_nsmul k, six_k, one_smul]

private def unitTwo : 𝟭 D ⟶ E ⋙ F := (2 : ℕ) • a.unit
private def counitThree : F ⋙ E ⟶ 𝟭 C := (3 : ℕ) • a.counit
private def b : E ⊣ F where
  unit := unitTwo
  counit := counitThree
  left_triangle_components V := by
    change E.map ((2 : ℕ) • a.unit.app V) ≫
      (3 : ℕ) • a.counit.app (E.obj V) = 𝟙 _
    rw [E.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      a.left_triangle_components]
    simpa only [smul_smul] using six_hom_C (𝟙 (E.obj V))
  right_triangle_components V := by
    change (2 : ℕ) • a.unit.app (F.obj V) ≫
      F.map ((3 : ℕ) • a.counit.app V) = 𝟙 _
    rw [F.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      a.right_triangle_components]
    simpa only [smul_smul] using six_hom_D (𝟙 (F.obj V))

private abbrev rightIso : F ≅ F := Iso.refl F
private abbrev leftIso := Adjunction.RightIsoComparison.comparison a b rightIso
private abbrev φ := Adjunction.ComonadChoice.iso a b rightIso
private abbrev G := a.toComonad
private abbrev H := b.toComonad
private abbrev P := Comonad.resolutionAugmented G M
private abbrev Q := Comonad.resolutionAugmented H M
private abbrev barIso := Adjunction.ComonadChoice.barIso a b rightIso M
private abbrev normalizedIso := Adjunction.ComonadChoice.normalizedIso a b rightIso M

private theorem identity_right_transport : a.ofNatIsoRight (Iso.refl F) = a := by
  apply Adjunction.ext
  apply NatTrans.ext
  funext V
  change a.unit.app V ≫ 𝟙 _ = a.unit.app V
  exact Category.comp_id _
private theorem left_component (V : D) : leftIso.hom.app V = (2 : ℕ) • 𝟙 (E.obj V) := by
  have h : leftIso = a.leftAdjointUniq b :=
    congrArg (fun adj => adj.leftAdjointUniq b) identity_right_transport
  rw [h]
  apply (a.homEquiv V (E.obj V)).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change (2 : ℕ) • a.unit.app V =
    a.unit.app V ≫ F.map ((2 : ℕ) • 𝟙 (E.obj V))
  rw [F.map_nsmul, F.map_id, Preadditive.comp_nsmul, Category.comp_id]
private theorem comonad_component (V : C) : φ.hom.app V = (2 : ℕ) • 𝟙 (G.obj V) := by
  rw [Adjunction.ComonadChoice.iso_hom_app, left_component]
  change E.map (𝟙 (F.obj V)) ≫ (2 : ℕ) • 𝟙 (G.obj V) = _
  rw [E.map_id, Category.id_comp]

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }
private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro x
  exact ⟨Polynomial.C x, Polynomial.eval_C⟩)
private theorem x_torsion (x : M) : (Polynomial.X : R) • x = 0 := by
  change evaluation Polynomial.X * x = 0
  simp [evaluation]
private theorem residue_nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) m
  rw [x_torsion, map_zero] at h
  have hz : (Polynomial.X : R) * s.hom m = 0 := h.symm
  have hm : s.hom m = 0 := (mul_eq_zero.1 hz).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs m
  change evaluation (s.hom m) = (1 : k) at hv
  rw [hm, map_zero] at hv
  exact zero_ne_one hv
private theorem target_nonprojective : ¬ Projective M := by
  intro h
  let _ : Projective M := h
  let _ : Epi residue := residue_epi
  exact residue_nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private instance : F.PreservesEpimorphisms where
  preserves f := (ModuleCat.epi_iff_surjective (F.map f)).2
    ((ModuleCat.epi_iff_surjective f).1 inferInstance)
private theorem restriction_exact (S : ShortComplex C) (h : S.Exact) : (S.map F).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  exact h
private instance : PreservesFiniteColimits F := by
  have h : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    ((Functor.exact_tfae F).out 2 4).mp restriction_exact
  exact h.2
private theorem raw_projective (n : ℕ) : Projective (P.left.obj (op ⦋n⦌)) := by
  let V := F.obj ((Comonad.comonadPow G n).obj M)
  have h : Projective V := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k V)
  rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_obj,
    Comonad.comonadPow_succ_obj_eq]
  exact a.map_projective V h
private abbrev ed := a.resolutionExtraDegeneracy M
private abbrev targetResolution :=
  Adjunction.ComonadChoice.targetResolution a b rightIso M F raw_projective ed

private def rawUnit : P.left.obj (op ⦋0⦌) :=
  (a.unit.app (F.obj M)).hom (show F.obj M from m)
private def rawUnitTwo : Q.left.obj (op ⦋0⦌) :=
  (b.unit.app (F.obj M)).hom (show F.obj M from m)
private theorem rawUnitTwo_eq : rawUnitTwo = (2 : ℕ) • rawUnit := rfl
private theorem barUnit : (barIso.hom.left.app (op ⦋0⦌)).hom rawUnit = rawUnitTwo := by
  have h : barIso.hom.left.app (op ⦋0⦌) = (2 : ℕ) • 𝟙 (G.obj M) :=
    (Adjunction.ComonadChoice.barIso_hom_left_app a b rightIso M 0).trans
      ((Comonad.powerMap_one_app φ.hom M).trans (comonad_component M))
  have hv := ConcreteCategory.congr_hom h rawUnit
  change (barIso.hom.left.app (op ⦋0⦌)).hom rawUnit = (2 : ℕ) • rawUnit at hv
  exact hv.trans rawUnitTwo_eq.symm
private theorem barDegreeOne : barIso.hom.left.app (op ⦋1⦌) =
    (4 : ℕ) • 𝟙 (P.left.obj (op ⦋1⦌)) := by
  rw [Adjunction.ComonadChoice.barIso_hom_left_app,
    Comonad.powerMap_succ_succ_app φ.hom 0 M, comonad_component, comonad_component]
  change ((2 : ℕ) • 𝟙 (G.obj (G.obj M))) ≫
    H.map ((2 : ℕ) • 𝟙 (G.obj M)) ≫ 𝟙 _ = (4 : ℕ) • 𝟙 _
  let _ : (H : C ⥤ C).Additive := inferInstance
  rw [Functor.map_nsmul, Functor.map_id, Category.comp_id,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
  simp only [smul_smul]

private theorem rawUnit_value : (P.hom.app (op ⦋0⦌)).hom rawUnit = m :=
  ConcreteCategory.congr_hom (a.right_triangle_components M) (show F.obj M from m)
private theorem rawUnitTwo_source_value : (P.hom.app (op ⦋0⦌)).hom rawUnitTwo = (2 : k) := by
  rw [rawUnitTwo_eq, map_nsmul, rawUnit_value]
  change (2 : k) • (1 : k) = 2
  rw [smul_eq_mul, mul_one]
private def positive : P.left.obj (op ⦋1⦌) := (ed.s 0).hom rawUnit
private theorem positive_face : (P.left.δ (0 : Fin 2)).hom positive = rawUnit :=
  ConcreteCategory.congr_hom (ed.s_comp_δ₀ 0) rawUnit
private theorem positive_ne_zero : positive ≠ 0 := by
  intro h
  have hz : rawUnit = 0 := positive_face.symm.trans
    ((congrArg (P.left.δ (0 : Fin 2)).hom h).trans (map_zero (P.left.δ (0 : Fin 2)).hom))
  have hzero := ((congrArg (P.hom.app (op ⦋0⦌)).hom hz).trans
    (map_zero (P.hom.app (op ⦋0⦌)).hom)).symm.trans rawUnit_value
  change (0 : k) = 1 at hzero
  exact zero_ne_one hzero
private theorem positive_image : (barIso.hom.left.app (op ⦋1⦌)).hom positive =
    (4 : ℕ) • positive := by
  have hv := ConcreteCategory.congr_hom barDegreeOne positive
  exact hv
private theorem positive_image_moved : (barIso.hom.left.app (op ⦋1⦌)).hom positive ≠ positive := by
  intro h
  have he : (4 : ℕ) • positive = positive := positive_image.symm.trans h
  have hf := congrArg (P.left.δ (0 : Fin 2)).hom he
  rw [map_nsmul, positive_face] at hf
  have hv := congrArg (P.hom.app (op ⦋0⦌)).hom hf
  rw [map_nsmul, rawUnit_value] at hv
  change (4 : k) = 1 at hv
  exact (by decide : (4 : k) ≠ 1) hv

private def normalizedUnit : (NormalizedAugmentation.complex P).X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex P.left).f 0).hom rawUnit
private def normalizedUnitTwo : (NormalizedAugmentation.complex Q).X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex Q.left).f 0).hom rawUnitTwo
private theorem projection_source : ((inclusionOfMooreComplexMap P.left).f 0).hom
    normalizedUnit = rawUnit := by
  let K := (alternatingFaceMapComplex C).obj P.left
  have h := congrArg (fun f : K ⟶ K => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap P.left)
  have h' : (DoldKan.PInftyToNormalizedMooreComplex P.left).f 0 ≫
      (inclusionOfMooreComplexMap P.left).f 0 = 𝟙 _ :=
    (HomologicalComplex.comp_f _ _ 0).symm.trans (h.trans DoldKan.PInfty_f_0)
  exact ConcreteCategory.congr_hom h' rawUnit
private theorem projection_target : ((inclusionOfMooreComplexMap Q.left).f 0).hom
    normalizedUnitTwo = rawUnitTwo := by
  let K := (alternatingFaceMapComplex C).obj Q.left
  have h := congrArg (fun f : K ⟶ K => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap Q.left)
  have h' : (DoldKan.PInftyToNormalizedMooreComplex Q.left).f 0 ≫
      (inclusionOfMooreComplexMap Q.left).f 0 = 𝟙 _ :=
    (HomologicalComplex.comp_f _ _ 0).symm.trans (h.trans DoldKan.PInfty_f_0)
  exact ConcreteCategory.congr_hom h' rawUnitTwo
private theorem normalizedUnit_value : ((NormalizedAugmentation.augmentation P).f 0).hom
    normalizedUnit = m := by
  change (P.hom.app (op ⦋0⦌)).hom
    (((inclusionOfMooreComplexMap P.left).f 0).hom normalizedUnit) = m
  rw [projection_source]
  exact ConcreteCategory.congr_hom (a.right_triangle_components M) (show F.obj M from m)
private theorem normalizedUnitTwo_value : ((NormalizedAugmentation.augmentation Q).f 0).hom
    normalizedUnitTwo = m := by
  change (Q.hom.app (op ⦋0⦌)).hom
    (((inclusionOfMooreComplexMap Q.left).f 0).hom normalizedUnitTwo) = m
  rw [projection_target]
  exact ConcreteCategory.congr_hom (b.right_triangle_components M) (show F.obj M from m)
private theorem normalizedUnit_change : (normalizedIso.hom.f 0).hom normalizedUnit =
    normalizedUnitTwo := by
  have h := DoldKan.PInftyToNormalizedMooreComplex_naturality barIso.hom.left
  have h₀ := congrArg (fun f : (alternatingFaceMapComplex C).obj P.left ⟶
    NormalizedAugmentation.complex Q => f.f 0) h
  have hv := ConcreteCategory.congr_hom h₀ rawUnit
  change ((DoldKan.PInftyToNormalizedMooreComplex Q.left).f 0).hom
      ((barIso.hom.left.app (op ⦋0⦌)).hom rawUnit) =
    (normalizedIso.hom.f 0).hom normalizedUnit at hv
  exact hv.symm.trans
    (congrArg ((DoldKan.PInftyToNormalizedMooreComplex Q.left).f 0).hom barUnit)

private def classMap (K : ChainComplex C ℕ) : K.X 0 ⟶ K.homology 0 :=
  (asIso (K.iCycles 0)).inv ≫ K.homologyπ 0
private theorem cycle_zero_naturality {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    (asIso (K.iCycles 0)).inv ≫ HomologicalComplex.cyclesMap f 0 =
      f.f 0 ≫ (asIso (L.iCycles 0)).inv := by
  apply (cancel_mono (L.iCycles 0)).1
  calc
    _ = (asIso (K.iCycles 0)).inv ≫
        (HomologicalComplex.cyclesMap f 0 ≫ L.iCycles 0) := Category.assoc _ _ _
    _ = (asIso (K.iCycles 0)).inv ≫ (K.iCycles 0 ≫ f.f 0) :=
      congrArg (fun g => (asIso (K.iCycles 0)).inv ≫ g) (HomologicalComplex.cyclesMap_i f 0)
    _ = f.f 0 := by rw [← Category.assoc, (asIso (K.iCycles 0)).inv_hom_id, Category.id_comp]
    _ = _ := by rw [Category.assoc, (asIso (L.iCycles 0)).inv_hom_id, Category.comp_id]
private theorem classMap_naturality {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    classMap K ≫ HomologicalComplex.homologyMap f 0 = f.f 0 ≫ classMap L := by
  change ((asIso (K.iCycles 0)).inv ≫ K.homologyπ 0) ≫
    HomologicalComplex.homologyMap f 0 = f.f 0 ≫ ((asIso (L.iCycles 0)).inv ≫ L.homologyπ 0)
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, cycle_zero_naturality, Category.assoc]
private theorem classMap_detector {K : ChainComplex C ℕ}
    (f : K ⟶ (ChainComplex.single₀ C).obj M) :
    classMap K ≫ HomologicalComplex.homologyMap f 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M).hom =
      f.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 M).hom := by
  rw [← Category.assoc, classMap_naturality, Category.assoc]
  change f.f 0 ≫ ((asIso (((ChainComplex.single₀ C).obj M).iCycles 0)).inv ≫
      (((ChainComplex.single₀ C).obj M).homologyπ 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M).hom)) = _
  rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
    (asIso (((ChainComplex.single₀ C).obj M).iCycles 0)).inv_hom_id, Category.id_comp]
private def unitClass : (NormalizedAugmentation.complex P).homology 0 :=
  (classMap (NormalizedAugmentation.complex P)).hom normalizedUnit
private def unitClassTwo : (NormalizedAugmentation.complex Q).homology 0 :=
  (classMap (NormalizedAugmentation.complex Q)).hom normalizedUnitTwo
private def detector : (NormalizedAugmentation.complex P).homology 0 ⟶ M :=
  HomologicalComplex.homologyMap (NormalizedAugmentation.augmentation P) 0 ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M).hom
private def detectorTwo : (NormalizedAugmentation.complex Q).homology 0 ⟶ M :=
  HomologicalComplex.homologyMap (NormalizedAugmentation.augmentation Q) 0 ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M).hom
private theorem unitClass_value : detector.hom unitClass = m := by
  have hv := ConcreteCategory.congr_hom
    (classMap_detector (NormalizedAugmentation.augmentation P)) normalizedUnit
  change detector.hom unitClass = ((NormalizedAugmentation.augmentation P).f 0).hom
    normalizedUnit at hv
  exact hv.trans normalizedUnit_value
private theorem unitClassTwo_value : detectorTwo.hom unitClassTwo = m := by
  have hv := ConcreteCategory.congr_hom
    (classMap_detector (NormalizedAugmentation.augmentation Q)) normalizedUnitTwo
  change detectorTwo.hom unitClassTwo = ((NormalizedAugmentation.augmentation Q).f 0).hom
    normalizedUnitTwo at hv
  exact hv.trans normalizedUnitTwo_value
private theorem unitClass_change :
    (HomologicalComplex.homologyMap normalizedIso.hom 0).hom unitClass = unitClassTwo := by
  have hv := ConcreteCategory.congr_hom (classMap_naturality normalizedIso.hom) normalizedUnit
  change (HomologicalComplex.homologyMap normalizedIso.hom 0).hom unitClass =
    (classMap (NormalizedAugmentation.complex Q)).hom
      ((normalizedIso.hom.f 0).hom normalizedUnit) at hv
  exact hv.trans (congrArg (classMap (NormalizedAugmentation.complex Q)).hom normalizedUnit_change)

private def coefficient (n : ℕ) : M ⟶ M := ModuleCat.ofHom ((n : R) • LinearMap.id)
private abbrev coefficientChain (n : ℕ) :=
  (normalizedMooreComplex C).map (Comonad.resolutionHom G (coefficient n)).left
private theorem coefficient_value (n : ℕ) : (coefficient n).hom m = (n : k) := by
  change evaluation (n : R) * (1 : k) = n
  rw [map_natCast, mul_one]
private theorem detector_coefficient (n : ℕ) :
    HomologicalComplex.homologyMap (coefficientChain n) 0 ≫ detector =
      detector ≫ coefficient n := by
  have h := NormalizedAugmentation.augmentation_naturality
    (Comonad.resolutionHom G (coefficient n))
  rw [Comonad.resolutionHom_right] at h
  change HomologicalComplex.homologyMap (coefficientChain n) 0 ≫
      (HomologicalComplex.homologyMap (NormalizedAugmentation.augmentation P) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M).hom) = _
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, h,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality, ← Category.assoc]
private theorem class_coefficient_value (n : ℕ) :
    detector.hom ((HomologicalComplex.homologyMap (coefficientChain n) 0).hom unitClass) =
      (n : k) := by
  have hv := ConcreteCategory.congr_hom (detector_coefficient n) unitClass
  change detector.hom ((HomologicalComplex.homologyMap (coefficientChain n) 0).hom unitClass) =
    (coefficient n).hom (detector.hom unitClass) at hv
  exact hv.trans ((congrArg (coefficient n).hom unitClass_value).trans (coefficient_value n))

private abbrev M₁ : ModuleCat.{1} R := ModuleCat.of R (ULift.{1} M)
private abbrev K₁ := (ModuleCat.tensorBifunctorAt.{0, 1, 0} R).obj M₁

example : (6 : k) = 1 := six_k
example : b.unit.app (F.obj M) = (2 : ℕ) • a.unit.app (F.obj M) := rfl
example : b.counit.app M = (3 : ℕ) • a.counit.app M := rfl
example : ¬ Projective M := target_nonprojective
example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := residue_nonsplit
example : leftIso.hom.app (F.obj M) = (2 : ℕ) • 𝟙 (E.obj (F.obj M)) := left_component _
example : rawUnitTwo = (2 : ℕ) • rawUnit := rawUnitTwo_eq
example : (P.hom.app (op ⦋0⦌)).hom rawUnitTwo = (2 : k) := rawUnitTwo_source_value
example : rawUnitTwo ≠ rawUnit := by
  intro h
  have hv := (congrArg (P.hom.app (op ⦋0⦌)).hom h).trans rawUnit_value
  rw [rawUnitTwo_source_value] at hv
  change (2 : k) = 1 at hv
  exact (by decide : (2 : k) ≠ 1) hv
example : (barIso.hom.left.app (op ⦋0⦌)).hom rawUnit = rawUnitTwo := barUnit
example : barIso.hom.left.app (op ⦋1⦌) = (4 : ℕ) • 𝟙 (P.left.obj (op ⦋1⦌)) := barDegreeOne
example : positive ≠ 0 := positive_ne_zero
example : (barIso.hom.left.app (op ⦋1⦌)).hom positive = (4 : ℕ) • positive := positive_image
example : (barIso.hom.left.app (op ⦋1⦌)).hom positive ≠ positive := positive_image_moved
example : (normalizedIso.hom.f 0).hom normalizedUnit = normalizedUnitTwo := normalizedUnit_change
example : ((NormalizedAugmentation.augmentation P).f 0).hom normalizedUnit = m :=
  normalizedUnit_value
example : ((NormalizedAugmentation.augmentation Q).f 0).hom normalizedUnitTwo = m :=
  normalizedUnitTwo_value
example : Projective (Q.left.obj (op ⦋1⦌)) :=
  Adjunction.ComonadChoice.targetRawProjective a b rightIso M 1 (raw_projective 1)
example : targetResolution.π = NormalizedAugmentation.augmentation Q :=
  Adjunction.ComonadChoice.targetResolution_π a b rightIso M F raw_projective ed
example : ((Comonad.adjunctionChoiceComparisonIso a b rightIso).hom.app (F.obj M)).f =
    (2 : ℕ) • 𝟙 (E.obj (F.obj M)) := left_component _
example : ((Comonad.cofreeComparisonIso φ).hom.app M).f = (2 : ℕ) • 𝟙 (G.obj M) :=
  comonad_component M
example : QuasiIso ((K₁.mapHomologicalComplex (ComplexShape.down ℕ)).map normalizedIso.hom) := by
  let _ : IsIso ((K₁.mapHomologicalComplex (ComplexShape.down ℕ)).map normalizedIso.hom) :=
    ((K₁.mapHomologicalComplex (ComplexShape.down ℕ)).mapIso normalizedIso).isIso_hom
  infer_instance
example : detector.hom unitClass = m := unitClass_value
example : detectorTwo.hom unitClassTwo = m := unitClassTwo_value
example : (HomologicalComplex.homologyMap normalizedIso.hom 0).hom unitClass = unitClassTwo :=
  unitClass_change
example : unitClass ≠ 0 := by
  intro h
  have hz := (congrArg detector.hom h).trans (map_zero detector.hom)
  have hv := hz.symm.trans unitClass_value
  change (0 : k) = 1 at hv
  exact zero_ne_one hv
example : detector.hom ((HomologicalComplex.homologyMap (coefficientChain 2) 0).hom unitClass) =
    (2 : k) := class_coefficient_value 2
example : detector.hom ((HomologicalComplex.homologyMap (coefficientChain 3) 0).hom unitClass) =
    (3 : k) := class_coefficient_value 3
example : (2 : k) ≠ 0 ∧ (3 : k) ≠ 0 := by decide

end AdjunctionChoiceScalarTests

end
