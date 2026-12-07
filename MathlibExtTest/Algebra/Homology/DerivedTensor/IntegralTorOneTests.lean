/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.ProjectiveComputation
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import MathlibExt.CategoryTheory.Abelian.LeftDerivedBifunctor
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Linear
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero integral Tor₁ class from the regular-by-two resolution

All tensors and derived functors here are over the integer ring, represented by its
commutative opposite ring for right modules. The first module is the actual principal
quotient ℤ/2ℤ supplied by the regular-element presentation; the coefficient module is ℤ/4ℤ.
Both modules are proved nonflat.

The existing projective resolution has multiplication by two as its first differential.
Tensoring it with the coefficient module gives a degree-one cycle detected by 2 modulo 4.
There is no incoming higher differential, so its actual first-Tor class is nonzero. The
coefficient endomorphism multiplying by two is nonzero, but kills that Tor class.

The projective augmentation supplies an actual quasi-isomorphism for the computation API.
Native K-projectivity and the actual replacement augmentation make the extended resolution
a homotopy retract of its K-flat replacement. This earns its K-flatness from actual data.
The tensor-with-single and extension comparisons identify the model's H⁻¹ with first Tor,
transporting the nonzero class and its actual coefficient-map behavior. Only existence of
the actual functorial replacement data remains a foundational input.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped ZeroObject

namespace MathlibExtTest.DerivedTensor.IntegralTorOne

private abbrev S := ℤᵐᵒᵖ
private abbrev C := ModuleCat.{0} S
private abbrev U : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev Y : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private abbrev YConcrete : C := ModuleCat.of S
  (U ⧸ ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2)
private abbrev X : C :=
  letI : Module S (ZMod 4)ᵐᵒᵖ := Module.compHom _ (Int.castRingHom (ZMod 4)).op
  ModuleCat.of S (ZMod 4)ᵐᵒᵖ

local instance : Module S X := X.isModule

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def P : ProjectiveResolution Y :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 twoRegular

private def quotientIso : Y ≅ YConcrete :=
  ModuleCat.RegularElement.quotientIsoRange.{0, 0} ℤ 2

private def oneU : U := ULift.up (op (1 : ℤ))
private def oneQuotient : YConcrete := Submodule.Quotient.mk oneU
private def oneY : Y := quotientIso.inv.hom oneQuotient

private lemma oneQuotient_ne_zero : oneQuotient ≠ 0 := by
  intro h
  have hm : oneU ∈ ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2 :=
    (Submodule.Quotient.mk_eq_zero
      (ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2)).mp h
  obtain ⟨r, hr⟩ :=
    (ModuleCat.RegularElement.mem_principalRightIdeal_iff.{0, 0} ℤ 2 oneU).mp hm
  change (2 : ℤ) * r = 1 at hr
  omega

private lemma two_oneQuotient : (op (2 : ℤ) : S) • oneQuotient = 0 := by
  change (Submodule.Quotient.mk ((op (2 : ℤ) : S) • oneU) :
    U ⧸ ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2) = 0
  apply (Submodule.Quotient.mk_eq_zero
    (ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2)).mpr
  apply (ModuleCat.RegularElement.mem_principalRightIdeal_iff.{0, 0}
    ℤ 2 ((op (2 : ℤ) : S) • oneU)).mpr
  exact ⟨1, by simp [oneU]⟩

private lemma quotientIso_oneY : quotientIso.hom.hom oneY = oneQuotient :=
  ModuleCat.hom_inv_apply quotientIso oneQuotient

private lemma oneY_ne_zero : oneY ≠ 0 := by
  intro h
  have hz := congrArg quotientIso.hom.hom h
  rw [map_zero] at hz
  exact oneQuotient_ne_zero (quotientIso_oneY.symm.trans hz)

private lemma two_oneY : (op (2 : ℤ) : S) • oneY = 0 := by
  change (op (2 : ℤ) : S) • quotientIso.inv.hom.hom oneQuotient = 0
  rw [← map_smul, two_oneQuotient, map_zero]

private lemma twoRegularOpp : IsRegular (op (2 : ℤ) : S) where
  left := by intro x y h; exact mul_left_cancel₀ (by decide : (op (2 : ℤ) : S) ≠ 0) h
  right := by intro x y h; exact mul_right_cancel₀ (by decide : (op (2 : ℤ) : S) ≠ 0) h

private lemma quotient_not_flat : ¬ Module.Flat S Y := by
  intro h
  letI : Module.Flat S Y := h
  have hi : Function.Injective (fun y : Y => (op (2 : ℤ) : S) • y) :=
    Module.Flat.isSMulRegular_of_isRegular (M := Y) twoRegularOpp
  have hz : (op (2 : ℤ) : S) • oneY = (op (2 : ℤ) : S) • (0 : Y) := by
    rw [two_oneY, smul_zero]
  exact oneY_ne_zero (hi hz)

private def oneX : X := op (1 : ZMod 4)
private def twoX : X := op (2 : ZMod 4)

private lemma twoX_ne_zero : twoX ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop h)

private lemma two_twoX : (op (2 : ℤ) : S) • twoX = 0 := by
  apply MulOpposite.unop_injective
  decide

private lemma coefficient_not_flat : ¬ Module.Flat S X := by
  intro h
  letI : Module.Flat S X := h
  have hr : IsRegular (op (4 : ℤ) : S) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (4 : ℤ) : S) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (4 : ℤ) : S) ≠ 0) h⟩
  have hi : Function.Injective (fun x : X => (op (4 : ℤ) : S) • x) :=
    Module.Flat.isSMulRegular_of_isRegular (M := X) hr
  have hz : (op (4 : ℤ) : S) • oneX = (op (4 : ℤ) : S) • (0 : X) := by
    apply MulOpposite.unop_injective
    decide
  have h0 := congrArg MulOpposite.unop (hi hz)
  exact (by decide : (1 : ZMod 4) ≠ 0) h0

private abbrev F : C ⥤ C ⥤ C := curriedTensor C
private abbrev H : C ⥤ C := F.flip.obj X
private abbrev TorOne : C := ((F.leftDerivedBifunctor 1).obj Y).obj X
private abbrev K : ChainComplex C ℕ :=
  (H.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

private def regularUnitIso : U ≅ 𝟙_ C where
  hom := ModuleCat.ofHom
    { toFun := ULift.down
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  inv := ModuleCat.ofHom
    { toFun := ULift.up
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

private def coefficientIso : K.X 1 ≅ X := (H.mapIso regularUnitIso) ≪≫ (λ_ X)
private def tau : K.X 1 := coefficientIso.inv.hom twoX

private lemma resolution_d : P.complex.d 1 0 = (op (2 : ℤ) : S) • (𝟙 U) := by
  change ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 2 =
    (op (2 : ℤ) : S) • (𝟙 U)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * op (2 : ℤ) = op (2 : ℤ) * x.down
  exact mul_comm _ _

private lemma tensor_d : K.d 1 0 = (op (2 : ℤ) : S) • (𝟙 (K.X 1)) := by
  have hd := congrArg (fun f : U ⟶ U => H.map f) resolution_d
  have hs := CategoryTheory.Functor.map_smul H (op (2 : ℤ)) (𝟙 U)
  have hi := CategoryTheory.Functor.map_id H U
  exact hd.trans (hs.trans (congrArg (fun f : H.obj U ⟶ H.obj U =>
    (op (2 : ℤ) : S) • f) hi))

private lemma tau_cycle : (K.d 1 0).hom tau = 0 := by
  let t : X →ₗ[S] K.X 1 := coefficientIso.inv.hom
  have h : (K.d 1 0).hom tau = (op (2 : ℤ) : S) • t twoX :=
    congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom tau) tensor_d
  exact h.trans ((t.map_smul (op (2 : ℤ)) twoX).symm.trans
    ((congrArg t two_twoX).trans t.map_zero))

private def representative : U ⟶ K.X 1 :=
  ModuleCat.RegularElement.regularHomFrom ℤ (K.X 1) tau

private lemma representative_one : representative.hom oneU = tau := by
  change (1 : S) • tau = tau
  exact one_smul S tau

private lemma representative_closed : representative ≫ K.d 1 0 = 0 := by
  apply (ModuleCat.RegularElement.regularHomEquiv ℤ (K.X 0)).injective
  change (K.d 1 0).hom (representative.hom oneU) = 0
  exact (congrArg (K.d 1 0).hom representative_one).trans tau_cycle

private def cycleLift : U ⟶ K.cycles 1 :=
  K.liftCycles representative 0 (ChainComplex.next_nat_succ 0) representative_closed

private lemma higher_d_zero : K.d 2 1 = 0 := by
  have hz : IsZero (K.X 2) := H.map_isZero
    (ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 0}
      ℤ 2 twoRegular 2 (by decide))
  exact hz.eq_of_src _ _

private def cyclesIso : K.cycles 1 ≅ K.homology 1 :=
  K.isoHomologyπ 2 1 (ChainComplex.prev ℕ 1) higher_d_zero

private def projectiveComputation : TorOne ≅ K.homology 1 := P.isoLeftDerivedObj H 1
private def classMap : U ⟶ TorOne := cycleLift ≫ cyclesIso.hom ≫ projectiveComputation.inv
private def detector : TorOne ⟶ X :=
  projectiveComputation.hom ≫ cyclesIso.inv ≫ K.iCycles 1 ≫ coefficientIso.hom
private def xi : TorOne := classMap.hom oneU

private lemma classMap_detector : classMap ≫ detector = representative ≫ coefficientIso.hom := by
  dsimp only [classMap, detector]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  simpa only [cycleLift, Category.assoc] using
    congrArg (fun f : U ⟶ K.X 1 => f ≫ coefficientIso.hom)
      (K.liftCycles_i representative 0 (ChainComplex.next_nat_succ 0) representative_closed)

private lemma detector_xi : detector.hom xi = twoX := by
  have h := congrArg (fun f : U ⟶ X => f.hom oneU) classMap_detector
  have hc := congrArg (fun f : X ⟶ X => f.hom twoX) coefficientIso.inv_hom_id
  exact h.trans ((congrArg coefficientIso.hom.hom representative_one).trans hc)

private lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  have hz : detector.hom xi = 0 := (congrArg detector.hom h).trans detector.hom.map_zero
  exact twoX_ne_zero (detector_xi.symm.trans hz)

private abbrev G : C ⥤ C := (F.leftDerivedBifunctor 1).obj Y
private def coefficientStep : X ⟶ X := (op (2 : ℤ) : S) • (𝟙 X)

private lemma tor_map_scalar (r : S) : G.map (r • (𝟙 X)) = r • (𝟙 TorOne) := by
  have h : F.flip.map (r • (𝟙 X)) = r • (𝟙 (F.flip.obj X)) := by
    ext A
    change (F.obj A).map (r • (𝟙 X)) = r • (𝟙 ((F.obj A).obj X))
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  change (NatTrans.leftDerived (F.flip.map (r • (𝟙 X))) 1).app Y = r • (𝟙 TorOne)
  rw [h, NatTrans.leftDerived_smul, NatTrans.leftDerived_id,
    NatTrans.app_smul, NatTrans.id_app]

private lemma coefficientStep_kills_xi : (G.map coefficientStep).hom xi = 0 := by
  have hi : Function.Injective detector.hom := by
    apply (ModuleCat.mono_iff_injective detector).mp
    dsimp only [detector]
    infer_instance
  apply hi
  rw [coefficientStep, tor_map_scalar]
  have h : detector.hom (((op (2 : ℤ) : S) • (𝟙 TorOne)).hom xi) =
      (op (2 : ℤ) : S) • twoX := by
    change detector.hom ((op (2 : ℤ) : S) • xi) = _
    rw [map_smul, detector_xi]
  exact h.trans (two_twoX.trans detector.hom.map_zero.symm)

private abbrev cochainResolution := P.complex.extend ComplexShape.embeddingDownNat
private def cochainAugmentation : cochainResolution ⟶
    (ModuleCat.DerivedTensor.KFlatReplacement.moduleComplex (R := S)).obj Y :=
  HomologicalComplex.extendMap P.π ComplexShape.embeddingDownNat ≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat Y 0 0 (by simp)).hom

private instance cochainAugmentation_quasiIso : QuasiIso cochainAugmentation := by
  dsimp only [cochainAugmentation]
  infer_instance

example : ¬ Module.Flat S Y := quotient_not_flat

example : ¬ Module.Flat S X := coefficient_not_flat

example : xi ≠ 0 ∧ detector.hom xi = op (2 : ZMod 4) := ⟨xi_ne_zero, detector_xi⟩

example : (coefficientStep.hom oneX : X) ≠ 0 := by
  intro h
  have hz := congrArg MulOpposite.unop h
  exact (by decide : (2 : ZMod 4) ≠ 0) hz

example : (G.map coefficientStep).hom xi = 0 := coefficientStep_kills_xi

example : cochainResolution.IsKProjective := inferInstance

example : QuasiIso cochainAugmentation := inferInstance

example [HasDerivedCategory C] (T : ModuleCat.DerivedTensor.KFlatReplacement S) :
    (T.derivedTensorModules.obj Y).obj X ≅
      DerivedCategory.Q.obj (cochainResolution ⊗
        (ModuleCat.DerivedTensor.KFlatReplacement.moduleComplex (R := S)).obj X) :=
  T.projectiveResolutionComputationIso P X

example [HasDerivedCategory C] (T : ModuleCat.DerivedTensor.KFlatReplacement S) :
    (T.derivedTensorModules.obj Y).map coefficientStep ≫
        (T.projectiveResolutionComputationIso P X).hom =
      (T.projectiveResolutionComputationIso P X).hom ≫ DerivedCategory.Q.map
        (cochainResolution ◁
          (ModuleCat.DerivedTensor.KFlatReplacement.moduleComplex (R := S)).map
            coefficientStep) :=
  T.projectiveResolutionComputationIso_coefficient_naturality P coefficientStep

section ModelTor

variable [HasDerivedCategory C] (T : ModuleCat.DerivedTensor.KFlatReplacement S)

private def modelComparison : ((T.tensorHomology (-1)).obj Y).obj X ≅ TorOne :=
  (T.projectiveResolutionTorOneNatIso P).app X

private def modelXi : ((T.tensorHomology (-1)).obj Y).obj X :=
  (modelComparison T).inv.hom xi

private lemma modelComparison_modelXi : (modelComparison T).hom.hom (modelXi T) = xi :=
  ModuleCat.hom_inv_apply (modelComparison T) xi

private lemma modelXi_ne_zero : modelXi T ≠ 0 := by
  intro h
  have hz := congrArg (modelComparison T).hom.hom h
  rw [map_zero] at hz
  exact xi_ne_zero ((modelComparison_modelXi T).symm.trans hz)

private lemma modelCoefficientStep_kills_xi :
    (((T.tensorHomology (-1)).obj Y).map coefficientStep).hom (modelXi T) = 0 := by
  have hi : Function.Injective (modelComparison T).hom.hom :=
    (ModuleCat.mono_iff_injective (modelComparison T).hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom
    ((T.projectiveResolutionTorOneNatIso P).hom.naturality coefficientStep) (modelXi T)
  change (modelComparison T).hom.hom
      ((((T.tensorHomology (-1)).obj Y).map coefficientStep).hom (modelXi T)) =
    (G.map coefficientStep).hom ((modelComparison T).hom.hom (modelXi T)) at h
  rw [modelComparison_modelXi, coefficientStep_kills_xi] at h
  exact h.trans (modelComparison T).hom.hom.map_zero.symm

example : ((T.tensorHomology (-1)).obj Y).obj X ≅ TorOne := modelComparison T

example : modelXi T ≠ 0 ∧ (modelComparison T).hom.hom (modelXi T) = xi :=
  ⟨modelXi_ne_zero T, modelComparison_modelXi T⟩

example : (((T.tensorHomology (-1)).obj Y).map coefficientStep).hom (modelXi T) = 0 :=
  modelCoefficientStep_kills_xi T

end ModelTor

end MathlibExtTest.DerivedTensor.IntegralTorOne
