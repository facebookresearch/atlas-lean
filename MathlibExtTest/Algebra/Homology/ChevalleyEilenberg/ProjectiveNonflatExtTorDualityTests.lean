/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveDerivedExtTorDuality
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveAbelianCoefficients
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveAbelianRightTensor
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A nonflat right coefficient and an earned injective ground target

Let `R = ℤ × ℤ` act on the abelian Lie algebra `ℤ` through its first
projection. The actual inclusion and projection exhibit a projective
nonfree ground Lie module. Right coefficients `ZMod 3` act through the
scalar augmentation and first projection. Multiplication by three is
injective on `R` but kills the nonzero tensor `1 ⊗ 1`, proving actual
ground nonflatness.

The ground target is the existing enough-injectives object under that
coefficient module. Its injection and injectivity come from the actual
native construction. No enveloping action on the target is supplied.
The original positive CE tensor class yields a nonzero Tor class and a
nonzero functional detected by the image of one under the injection.
The new ground-linear duality gives a nonzero native Ext class with
left coefficient `Hom_R(N,I)`. Right coefficient doubling acts by
precomposition and ground target doubling acts by postcomposition;
both carry the class to the functional detected by the image of two.
The images of zero, one and two are distinguished by the actual
monomorphism, rather than by an assumed target representation.
-/

noncomputable section

open CategoryTheory ChevalleyEilenberg MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.ProjectiveNonflatExtTorDuality

private abbrev R := ℤ × ℤ
private instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra
private instance : LieRing ℤ := LieRing.ofAssociativeRing
private instance : LieAlgebra R ℤ := LieAlgebra.ofAssociativeAlgebra
private instance : IsLieAbelian ℤ where
  trivial x y := by
    change x * y - y * x = 0
    rw [mul_comm x y, sub_self]

private def inclusion : ℤ →ₗ[R] R where
  toFun z := (z, 0)
  map_add' _ _ := rfl
  map_smul' r z := by
    change (r.1 * z, 0) = (r.1 * z, r.2 * 0)
    simp
private def projection : R →ₗ[R] ℤ where
  toFun r := r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private instance : Module.Projective R ℤ :=
  Module.Projective.of_split inclusion projection (by ext z; rfl)
private lemma notFree : ¬ Module.Free R ℤ := by
  intro h
  letI : Module.Free R ℤ := h
  have h0 : ((0, 1) : R) = 0 := eq_of_smul_eq_smul (α := ℤ) (fun z => by
    change (0 : ℤ) * z = 0 * z
    rfl)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd h0)

private abbrev U := UniversalEnvelopingAlgebra R ℤ
private def coefficientRingMap : R →+* ZMod 3 :=
  (Int.castRingHom (ZMod 3)).comp (RingHom.fst ℤ ℤ)
private def coefficientEnvelopingMap : U →+* ZMod 3 :=
  coefficientRingMap.comp (UniversalEnvelopingAlgebra.augmentation R ℤ).toRingHom
private def coefficientOppositeMap : Uᵐᵒᵖ →+* ZMod 3 where
  toFun a := coefficientEnvelopingMap (unop a)
  map_zero' := coefficientEnvelopingMap.map_zero
  map_one' := coefficientEnvelopingMap.map_one
  map_add' a b := coefficientEnvelopingMap.map_add (unop a) (unop b)
  map_mul' a b := by
    change coefficientEnvelopingMap (unop b * unop a) =
      coefficientEnvelopingMap (unop a) * coefficientEnvelopingMap (unop b)
    rw [map_mul, mul_comm]
private instance : Module Uᵐᵒᵖ (ZMod 3) :=
  Module.compHom (ZMod 3) coefficientOppositeMap
private abbrev N : ModuleCat.{0} Uᵐᵒᵖ := ModuleCat.of Uᵐᵒᵖ (ZMod 3)
private abbrev Q := rightCoefficients R ℤ N
private abbrev NR : ModuleCat.{0} R :=
  (ModuleCat.restrictScalars (algebraMap R Uᵐᵒᵖ)).obj N
private abbrev I : ModuleCat.{0} R := Injective.under NR
private def j : NR ⟶ I := Injective.ι NR
private instance : Injective I := inferInstance
private instance : Mono j := inferInstance
private abbrev M : ModuleCat.{0} U := ModuleCat.BalancedTensor.rightCoefficientHom R U N I
private abbrev C := rightEnvelopingCoefficientComplex R ℤ N
private abbrev D := leftCoefficientCochainComplex R ℤ M

private instance :
    (ModuleCat.BalancedTensor.functor R U N : ModuleCat.{0} U ⥤ ModuleCat.{0} R).Additive :=
  ModuleCat.BalancedTensor.additive R U N

private lemma ground_smul (r : R) (m : Q) : r • m = coefficientRingMap r * m := by
  change coefficientEnvelopingMap (algebraMap R U r) * m = coefficientRingMap r * m
  have h : UniversalEnvelopingAlgebra.augmentation R ℤ (algebraMap R U r) = r := by
    simpa using (UniversalEnvelopingAlgebra.augmentation R ℤ).commutes r
  rw [coefficientEnvelopingMap, RingHom.comp_apply, h]
private lemma generator_smul (x : ℤ) (m : N) : op (UniversalEnvelopingAlgebra.ι R x) • m = 0 := by
  change coefficientEnvelopingMap (UniversalEnvelopingAlgebra.ι R x) * m = 0
  rw [coefficientEnvelopingMap, RingHom.comp_apply,
    UniversalEnvelopingAlgebra.augmentation_ι, map_zero, zero_mul]
private lemma triple_coefficient (m : Q) : (3 : R) • m = 0 := by
  rw [ground_smul]
  change (3 : ZMod 3) * m = 0
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
private lemma double_one : (2 : R) • (1 : Q) = 2 := by
  rw [ground_smul]
  exact mul_one _
private def triple : R →ₗ[R] R := (3 : R) • LinearMap.id
private lemma triple_injective : Function.Injective triple := by
  intro x y h
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    change (3 : ℤ) * x.1 = 3 * y.1 at h'
    exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h'
  · have h' := congrArg Prod.snd h
    change (3 : ℤ) * x.2 = 3 * y.2 at h'
    exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h'
private def groundTensor : R ⊗[R] Q := (1 : R) ⊗ₜ[R] (1 : Q)
private lemma groundTensor_nonzero : groundTensor ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.lid R Q) h
  rw [map_zero] at h'
  change (TensorProduct.lid R Q) ((1 : R) ⊗ₜ[R] (1 : Q)) = 0 at h'
  rw [TensorProduct.lid_tmul, one_smul] at h'
  exact (by decide : (1 : ZMod 3) ≠ 0) h'
private lemma groundTensor_triple : triple.rTensor Q groundTensor = 0 := by
  change TensorProduct.map triple LinearMap.id ((1 : R) ⊗ₜ[R] (1 : Q)) = 0
  rw [TensorProduct.map_tmul]
  change ((3 : R) • (1 : R)) ⊗ₜ[R] (1 : Q) = 0
  rw [TensorProduct.smul_tmul', triple_coefficient, TensorProduct.tmul_zero]
private lemma coefficient_notFlat : ¬ Module.Flat R Q := by
  intro h
  letI : Module.Flat R Q := h
  have hi := Module.Flat.rTensor_preserves_injective_linearMap triple triple_injective
  exact groundTensor_nonzero (hi (groundTensor_triple.trans (triple.rTensor Q).map_zero.symm))

private lemma j_injective : Function.Injective j.hom :=
  (ModuleCat.mono_iff_injective j).1 inferInstance
private lemma j_one_nonzero : j.hom (1 : NR) ≠ 0 := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0) (j_injective (h.trans j.hom.map_zero.symm))
private lemma j_two_nonzero : j.hom (2 : NR) ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 3) ≠ 0) (j_injective (h.trans j.hom.map_zero.symm))
private lemma j_two_ne_one : j.hom (2 : NR) ≠ j.hom (1 : NR) := by
  intro h
  exact (by decide : (2 : ZMod 3) ≠ 1) (j_injective h)

private def multiplication : ℤ →ₗ[R] Q →ₗ[R] Q where
  toFun z :=
    { toFun := fun m => (z : ZMod 3) * m
      map_add' m n := mul_add _ _ _
      map_smul' r m := by rw [ground_smul, ground_smul]; exact mul_left_comm _ _ _ }
  map_add' z z' := by ext m; rw [Int.cast_add, add_mul]
  map_smul' r z := by
    ext m
    change ((r.1 * z : ℤ) : ZMod 3) * m = r • ((z : ZMod 3) * m)
    rw [ground_smul]
    change ((r.1 * z : ℤ) : ZMod 3) * m = (r.1 : ZMod 3) * ((z : ZMod 3) * m)
    rw [Int.cast_mul, mul_assoc]
private def tensorDetector : (⋀[R]^1 ℤ) ⊗[R] Q →ₗ[R] Q :=
  TensorProduct.lift (multiplication.comp (exteriorPower.oneEquiv R ℤ).toLinearMap)
private def oneWedge : ⋀[R]^1 ℤ := exteriorPower.ιMulti R 1 (fun _ => (1 : ℤ))
private def oneTensor : C.X 1 := oneWedge ⊗ₜ[R] (1 : Q)
private lemma tensorDetector_one : tensorDetector oneTensor = 1 := by
  change TensorProduct.lift (multiplication.comp (exteriorPower.oneEquiv R ℤ).toLinearMap)
    (oneWedge ⊗ₜ[R] (1 : Q)) = 1
  rw [TensorProduct.lift.tmul]
  change ((exteriorPower.oneEquiv R ℤ oneWedge : ℤ) : ZMod 3) * 1 = 1
  rw [oneWedge, exteriorPower.oneEquiv_ιMulti]
  rfl
private def degreeOneIso : C.homology 1 ≅ ModuleCat.of R ((⋀[R]^1 ℤ) ⊗[R] Q) :=
  rightCoefficientHomologyIsoTensorOfAbelian R ℤ N generator_smul 1
private def rightClass : C.homology 1 := degreeOneIso.inv oneTensor
private def torIso : C.homology 1 ≅ projectiveDualityTor R ℤ N 1 :=
  projectiveRightCoefficientHomologyIsoTorAt.{0, 0, 0, 0} R ℤ N 1
private def torOne : projectiveDualityTor R ℤ N 1 := torIso.hom rightClass
private def phiOne : projectiveDualityTor R ℤ N 1 →ₗ[R] I :=
  j.hom.comp (tensorDetector.comp (degreeOneIso.hom.hom.comp torIso.inv.hom))
private def phiTwo : projectiveDualityTor R ℤ N 1 →ₗ[R] I := (2 : R) • phiOne
private lemma phiOne_value : phiOne torOne = j.hom (1 : NR) := by
  change j.hom (tensorDetector (degreeOneIso.hom
    (torIso.toLinearEquiv.symm (torIso.toLinearEquiv rightClass)))) = j.hom (1 : NR)
  rw [LinearEquiv.symm_apply_apply]
  change j.hom (tensorDetector (degreeOneIso.toLinearEquiv
    (degreeOneIso.toLinearEquiv.symm oneTensor))) = _
  rw [LinearEquiv.apply_symm_apply, tensorDetector_one]
private lemma phiTwo_value : phiTwo torOne = j.hom (2 : NR) := by
  change (2 : R) • phiOne torOne = j.hom (2 : NR)
  rw [phiOne_value]
  exact (j.hom.map_smul (2 : R) (1 : NR)).symm.trans (congrArg j.hom double_one)
private lemma phiOne_nonzero : phiOne ≠ 0 := by
  intro h
  have h' := LinearMap.congr_fun h torOne
  rw [phiOne_value, LinearMap.zero_apply] at h'
  exact j_one_nonzero h'
private lemma phiTwo_nonzero : phiTwo ≠ 0 := by
  intro h
  have h' := LinearMap.congr_fun h torOne
  rw [phiTwo_value, LinearMap.zero_apply] at h'
  exact j_two_nonzero h'
private lemma phiTwo_ne_one : phiTwo ≠ phiOne := by
  intro h
  have h' := LinearMap.congr_fun h torOne
  rw [phiTwo_value, phiOne_value] at h'
  exact j_two_ne_one h'

private def extIso := projectiveExtIsoTorHom.{0, 0, 0, 0} R ℤ N I 1
private def extOne : leftEnvelopingExt R ℤ M 1 := extIso.inv phiOne
private def extTwo : leftEnvelopingExt R ℤ M 1 := extIso.inv phiTwo
private def extDetector (x : leftEnvelopingExt R ℤ M 1) : I := extIso.hom x torOne
private lemma extDetector_one : extDetector extOne = j.hom (1 : NR) := by
  change (extIso.toLinearEquiv (extIso.toLinearEquiv.symm phiOne)) torOne = _
  rw [LinearEquiv.apply_symm_apply]
  exact phiOne_value
private lemma extDetector_two : extDetector extTwo = j.hom (2 : NR) := by
  change (extIso.toLinearEquiv (extIso.toLinearEquiv.symm phiTwo)) torOne = _
  rw [LinearEquiv.apply_symm_apply]
  exact phiTwo_value
private lemma extOne_nonzero : extOne ≠ 0 :=
  projectiveExtIsoTorHom_inv_nonzero R ℤ N I 1 phiOne phiOne_nonzero
private lemma extTwo_nonzero : extTwo ≠ 0 :=
  projectiveExtIsoTorHom_inv_nonzero R ℤ N I 1 phiTwo phiTwo_nonzero
private lemma extTwo_ne_one : extTwo ≠ extOne := by
  intro h
  have h' := congrArg extIso.toLinearEquiv h
  change extIso.toLinearEquiv (extIso.toLinearEquiv.symm phiTwo) =
    extIso.toLinearEquiv (extIso.toLinearEquiv.symm phiOne) at h'
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h'
  exact phiTwo_ne_one h'

private def twice : N ⟶ N := (2 : R) • 𝟙 N
private def coefficientChainMap : C ⟶ C := projectiveRightDualityCoefficientMap R ℤ N twice
private lemma coefficientChainMap_scalar : coefficientChainMap = (2 : R) • 𝟙 C := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x m
  change ((coefficientComplexMap R ℤ Q (rightCoefficientsMap R ℤ twice)).f n).hom
    (x ⊗ₜ[R] m) = (2 : R) • (x ⊗ₜ[R] m)
  rw [coefficientComplexMap_f_tmul]
  change x ⊗ₜ[R] ((2 : R) • m) = (2 : R) • (x ⊗ₜ[R] m)
  exact TensorProduct.tmul_smul _ _ _
private lemma coefficientHomology_scalar : HomologicalComplex.homologyMap coefficientChainMap 1 =
    (2 : R) • 𝟙 (C.homology 1) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) 1
  change H.map coefficientChainMap = _
  rw [coefficientChainMap_scalar, H.map_smul, H.map_id]
private def torTwice : projectiveDualityTor R ℤ N 1 ⟶ projectiveDualityTor R ℤ N 1 :=
  (ModuleCat.BalancedTensor.groundCoefficientDerivedMap R twice 1).app
    (liftedEnvelopingTrivial.{0, 0, 0} R ℤ)
private lemma torTwice_scalar : torTwice = (2 : R) • 𝟙 (projectiveDualityTor R ℤ N 1) := by
  apply (cancel_epi torIso.hom).1
  rw [← projectiveRightCoefficientHomologyIsoTorAt_coefficient_naturality.{0, 0, 0, 0} R ℤ twice 1]
  change HomologicalComplex.homologyMap coefficientChainMap 1 ≫ torIso.hom = _
  rw [coefficientHomology_scalar]
  apply ModuleCat.hom_ext
  ext c
  change torIso.hom ((2 : R) • c) = (2 : R) • torIso.hom c
  exact torIso.hom.hom.map_smul 2 c
private lemma phiOne_precomp : phiOne.comp torTwice.hom = phiTwo := by
  apply LinearMap.ext
  intro t
  rw [torTwice_scalar]
  change phiOne ((2 : R) • t) = (2 : R) • phiOne t
  exact phiOne.map_smul 2 t
private def homCoefficientTwice : M ⟶ M :=
  ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U twice I
private def extTwice : leftEnvelopingExt R ℤ M 1 ⟶ leftEnvelopingExt R ℤ M 1 :=
  (projectiveLeftExtFunctor R ℤ 1).map homCoefficientTwice
private lemma extTwice_one : extTwice.hom extOne = extTwo := by
  apply extIso.toLinearEquiv.injective
  have h := congrArg (fun f => f.hom extOne)
    (projectiveExtIsoTorHom_naturality_coefficient.{0, 0, 0, 0} R ℤ I twice 1)
  change extIso.hom (extTwice.hom extOne) =
    (projectiveTorHomPrecomp R ℤ I twice 1).hom (extIso.hom extOne) at h
  have hv : extIso.hom extOne = phiOne := extIso.toLinearEquiv.apply_symm_apply phiOne
  rw [hv] at h
  change extIso.hom (extTwice.hom extOne) = phiOne.comp torTwice.hom at h
  rw [phiOne_precomp] at h
  exact h.trans (extIso.toLinearEquiv.apply_symm_apply phiTwo).symm

private def targetTwice : I ⟶ I := (2 : R) • 𝟙 I
private def homTargetTwice : M ⟶ M := ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N targetTwice
private lemma two_variances_same : homCoefficientTwice = homTargetTwice := by
  apply ModuleCat.hom_ext
  ext f n
  change (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U twice I).hom f n =
    (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N targetTwice).hom f n
  rw [ModuleCat.BalancedTensor.rightCoefficientHomPrecomp_apply,
    ModuleCat.BalancedTensor.rightCoefficientHomPostcomp_apply]
  change f ((2 : R) • n) = (2 : R) • f n
  exact f.map_smul 2 n
private lemma extTargetTwice_one :
    ((projectiveLeftExtFunctor R ℤ 1).map homTargetTwice).hom extOne = extTwo := by
  rw [← two_variances_same]
  exact extTwice_one

private lemma hom_generator_zero (x : ℤ) (f : M) : UniversalEnvelopingAlgebra.ι R x • f = 0 :=
  projectiveDualCoefficient_generator_zero R ℤ N I generator_smul x f
private def tensorFunctional : C.X 1 →ₗ[R] I := j.hom.comp tensorDetector
private def actualCochain : D.X 1 :=
  ((projectiveCoefficientDualCochainIso.{0, 0, 0, 0} R ℤ N I).inv.f 1).hom
    (ModuleCat.ofHom tensorFunctional)
private lemma actualCochain_value : actualCochain oneWedge (1 : N) = j.hom (1 : NR) := by
  let e := projectiveCoefficientDualCochainIso.{0, 0, 0, 0} R ℤ N I
  have h := congrArg (fun f => ((f.f 1).hom (ModuleCat.ofHom tensorFunctional)).hom oneTensor)
    (Iso.inv_hom_id e)
  change (((e.hom.f 1).hom actualCochain).hom oneTensor) = tensorFunctional oneTensor at h
  rw [projectiveCoefficientDualCochainIso_hom_f_apply] at h
  change actualCochain oneWedge (1 : N) = j.hom (tensorDetector oneTensor) at h
  rw [tensorDetector_one] at h
  exact h
private lemma actualCochain_nonzero : actualCochain ≠ 0 := by
  intro h
  have h' := congrArg (fun f : D.X 1 => f oneWedge (1 : N)) h
  rw [actualCochain_value] at h'
  exact j_one_nonzero h'
private def leftDegreeIso := leftCoefficientHomologyIsoHomOfAbelian R ℤ M hom_generator_zero 1
private def actualCohomologyClass : D.homology 1 := leftDegreeIso.inv actualCochain
private lemma actualCohomologyClass_nonzero : actualCohomologyClass ≠ 0 := by
  intro h
  have h' := congrArg leftDegreeIso.toLinearEquiv h
  change leftDegreeIso.toLinearEquiv (leftDegreeIso.toLinearEquiv.symm actualCochain) =
    leftDegreeIso.toLinearEquiv 0 at h'
  rw [LinearEquiv.apply_symm_apply, leftDegreeIso.toLinearEquiv.map_zero] at h'
  exact actualCochain_nonzero h'
private lemma actualNativeExt_nonzero :
    (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).hom actualCohomologyClass ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).toLinearEquiv
  exact actualCohomologyClass_nonzero (e.injective (h.trans e.map_zero.symm))

private def derivedIso := projectiveDerivedExtIsoTorHom.{0, 0, 0, 0} R ℤ N I 1
private def derivedOne := derivedIso.inv phiOne
private def derivedTwo := derivedIso.inv phiTwo
private lemma derivedOne_nonzero : derivedOne ≠ 0 := by
  intro h
  have h' := congrArg derivedIso.toLinearEquiv h
  change derivedIso.toLinearEquiv (derivedIso.toLinearEquiv.symm phiOne) =
    derivedIso.toLinearEquiv 0 at h'
  rw [LinearEquiv.apply_symm_apply, derivedIso.toLinearEquiv.map_zero] at h'
  exact phiOne_nonzero h'
private lemma derivedTwice_one :
    ((projectiveLeftDerivedExtFunctor R ℤ 1).map homCoefficientTwice).hom derivedOne = derivedTwo := by
  apply derivedIso.toLinearEquiv.injective
  have h := congrArg (fun f => f.hom derivedOne)
    (projectiveDerivedExtIsoTorHom_naturality_coefficient.{0, 0, 0, 0} R ℤ N I twice 1)
  change derivedIso.hom
      (((projectiveLeftDerivedExtFunctor R ℤ 1).map homCoefficientTwice).hom derivedOne) =
    (projectiveTorHomPrecomp R ℤ I twice 1).hom (derivedIso.hom derivedOne) at h
  have hv : derivedIso.hom derivedOne = phiOne := derivedIso.toLinearEquiv.apply_symm_apply phiOne
  rw [hv] at h
  change derivedIso.hom
      (((projectiveLeftDerivedExtFunctor R ℤ 1).map homCoefficientTwice).hom derivedOne) =
    phiOne.comp torTwice.hom at h
  rw [phiOne_precomp] at h
  exact h.trans (derivedIso.toLinearEquiv.apply_symm_apply phiTwo).symm
private def rightDerivedIso := projectiveRightDerivedIsoTorHom.{0, 0, 0, 0} R ℤ N I 1
private def rightDerivedOne := rightDerivedIso.inv phiOne
private def rightDerivedTwo := rightDerivedIso.inv phiTwo
private lemma rightDerivedOne_nonzero : rightDerivedOne ≠ 0 := by
  intro h
  have h' := congrArg rightDerivedIso.toLinearEquiv h
  change rightDerivedIso.toLinearEquiv (rightDerivedIso.toLinearEquiv.symm phiOne) =
    rightDerivedIso.toLinearEquiv 0 at h'
  rw [LinearEquiv.apply_symm_apply, rightDerivedIso.toLinearEquiv.map_zero] at h'
  exact phiOne_nonzero h'
private lemma rightDerivedTwice_one :
    ((projectiveLeftRightDerivedFunctor R ℤ 1).map homCoefficientTwice).hom rightDerivedOne =
      rightDerivedTwo := by
  apply rightDerivedIso.toLinearEquiv.injective
  have h := congrArg (fun f => f.hom rightDerivedOne)
    (projectiveRightDerivedIsoTorHom_naturality_coefficient.{0, 0, 0, 0} R ℤ N I twice 1)
  change rightDerivedIso.hom
      (((projectiveLeftRightDerivedFunctor R ℤ 1).map homCoefficientTwice).hom rightDerivedOne) =
    (projectiveTorHomPrecomp R ℤ I twice 1).hom (rightDerivedIso.hom rightDerivedOne) at h
  have hv : rightDerivedIso.hom rightDerivedOne = phiOne :=
    rightDerivedIso.toLinearEquiv.apply_symm_apply phiOne
  rw [hv] at h
  change rightDerivedIso.hom
      (((projectiveLeftRightDerivedFunctor R ℤ 1).map homCoefficientTwice).hom rightDerivedOne) =
    phiOne.comp torTwice.hom at h
  rw [phiOne_precomp] at h
  exact h.trans (rightDerivedIso.toLinearEquiv.apply_symm_apply phiTwo).symm

example : Module.Projective R ℤ ∧ ¬ Module.Free R ℤ := ⟨inferInstance, notFree⟩
example : ¬ Module.Flat R Q := coefficient_notFlat
example : groundTensor ≠ 0 ∧ triple.rTensor Q groundTensor = 0 := ⟨groundTensor_nonzero, groundTensor_triple⟩
example : Injective I := inferInstance
example : Mono j ∧ Function.Injective j.hom := ⟨inferInstance, j_injective⟩
example : j.hom (1 : NR) ≠ 0 := j_one_nonzero
example : j.hom (2 : NR) ≠ j.hom (1 : NR) ∧ j.hom (2 : NR) ≠ 0 := ⟨j_two_ne_one, j_two_nonzero⟩
example : phiOne torOne = j.hom (1 : NR) ∧ phiOne ≠ 0 := ⟨phiOne_value, phiOne_nonzero⟩
example : phiTwo torOne = j.hom (2 : NR) ∧ phiTwo ≠ phiOne ∧ phiTwo ≠ 0 :=
  ⟨phiTwo_value, phiTwo_ne_one, phiTwo_nonzero⟩
example : extDetector extOne = j.hom (1 : NR) ∧ extOne ≠ 0 := ⟨extDetector_one, extOne_nonzero⟩
example : extDetector extTwo = j.hom (2 : NR) ∧ extTwo ≠ extOne ∧ extTwo ≠ 0 :=
  ⟨extDetector_two, extTwo_ne_one, extTwo_nonzero⟩
example : torTwice = (2 : R) • 𝟙 (projectiveDualityTor R ℤ N 1) := torTwice_scalar
example : phiOne.comp torTwice.hom = phiTwo := phiOne_precomp
example : extTwice.hom extOne = extTwo := extTwice_one
example : homCoefficientTwice = homTargetTwice := two_variances_same
example : ((projectiveLeftExtFunctor R ℤ 1).map homTargetTwice).hom extOne = extTwo := extTargetTwice_one
example : extTwice.hom extOne ≠ 0 := by rw [extTwice_one]; exact extTwo_nonzero
example : extTwice.hom extOne ≠ extOne := by rw [extTwice_one]; exact extTwo_ne_one
example (x : ℤ) (f : M) : UniversalEnvelopingAlgebra.ι R x • f = 0 := hom_generator_zero x f
example : actualCochain oneWedge (1 : N) = j.hom (1 : NR) ∧ actualCochain ≠ 0 :=
  ⟨actualCochain_value, actualCochain_nonzero⟩
example : actualCohomologyClass ≠ 0 := actualCohomologyClass_nonzero
example : (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).hom actualCohomologyClass ≠ 0 :=
  actualNativeExt_nonzero
example (n : ℕ) : leftEnvelopingExt R ℤ M n ≅ ModuleCat.of R (projectiveDualityTor R ℤ N n →ₗ[R] I) :=
  projectiveExtIsoTorHom R ℤ N I n

example : derivedOne ≠ 0 := derivedOne_nonzero
example : ((projectiveLeftDerivedExtFunctor R ℤ 1).map homCoefficientTwice).hom derivedOne =
    derivedTwo := derivedTwice_one
example : ((projectiveLeftDerivedExtFunctor R ℤ 1).map homTargetTwice).hom derivedOne =
    derivedTwo := by rw [← two_variances_same]; exact derivedTwice_one
example : rightDerivedOne ≠ 0 := rightDerivedOne_nonzero
example : ((projectiveLeftRightDerivedFunctor R ℤ 1).map homCoefficientTwice).hom rightDerivedOne =
    rightDerivedTwo := rightDerivedTwice_one
example : ((projectiveLeftRightDerivedFunctor R ℤ 1).map homTargetTwice).hom rightDerivedOne =
    rightDerivedTwo := by rw [← two_variances_same]; exact rightDerivedTwice_one

end MathlibExtTest.ProjectiveNonflatExtTorDuality
