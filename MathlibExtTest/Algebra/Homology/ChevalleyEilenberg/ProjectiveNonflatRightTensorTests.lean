/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveAbelianRightTensor
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveTorCoefficientNaturality
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveRightTensorSequence
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A detected projective CE tensor class and its actual Tor maps

The ring `R = ℤ × ℤ` acts on the abelian Lie algebra `ℤ` through the
first projection. The inclusion `z ↦ (z,0)` and projection `(a,b) ↦ a`
earn projectivity; the nonzero annihilating idempotent `(0,1)` rules out
freeness. The right enveloping coefficient `ZMod 3` has action through
the scalar augmentation and first projection. Its ground nonflatness is
witnessed by the injective multiplication-by-three map on the regular
module and the nonzero killed tensor `1 ⊗ 1`.

The actual exterior-first degree-one tensor `(1) ⊗ 1` is detected by
reduction and multiplication modulo three. The original CE differential
vanishes by its bracket-and-action formula, so the native homology class
is nonzero. The projective CE comparison carries it to a nonzero balanced
Tor value. Coefficient doubling and the enveloping map induced by Lie
doubling each carry the value to the detected class two. The latter map
is the independently constructed native algebra-changing derived square.
-/

noncomputable section

open CategoryTheory ChevalleyEilenberg MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.ProjectiveNonflatRightTensor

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
private abbrev C := rightEnvelopingCoefficientComplex R ℤ N

private instance :
    (ModuleCat.BalancedTensor.functor R U N : ModuleCat.{0} U ⥤ ModuleCat.{0} R).Additive :=
  ModuleCat.BalancedTensor.additive R U N

private lemma ground_smul (r : R) (m : Q) : r • m = coefficientRingMap r * m := by
  change coefficientEnvelopingMap (algebraMap R U r) * m = coefficientRingMap r * m
  have h : UniversalEnvelopingAlgebra.augmentation R ℤ (algebraMap R U r) = r := by
    simpa using (UniversalEnvelopingAlgebra.augmentation R ℤ).commutes r
  rw [coefficientEnvelopingMap, RingHom.comp_apply, h]

private lemma generator_smul (x : ℤ) (m : N) :
    op (UniversalEnvelopingAlgebra.ι R x) • m = 0 := by
  change coefficientEnvelopingMap (UniversalEnvelopingAlgebra.ι R x) * m = 0
  rw [coefficientEnvelopingMap, RingHom.comp_apply,
    UniversalEnvelopingAlgebra.augmentation_ι, map_zero, zero_mul]

private lemma triple_coefficient (m : Q) : (3 : R) • m = 0 := by
  rw [ground_smul]
  change (3 : ZMod 3) * m = 0
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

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

private def multiplication : ℤ →ₗ[R] Q →ₗ[R] Q where
  toFun z :=
    { toFun := fun m => (z : ZMod 3) * m
      map_add' m n := mul_add _ _ _
      map_smul' r m := by
        rw [ground_smul, ground_smul]
        exact mul_left_comm _ _ _ }
  map_add' z z' := by
    ext m
    rw [Int.cast_add, add_mul]
  map_smul' r z := by
    ext m
    change ((r.1 * z : ℤ) : ZMod 3) * m = r • ((z : ZMod 3) * m)
    rw [ground_smul]
    change ((r.1 * z : ℤ) : ZMod 3) * m = (r.1 : ZMod 3) * ((z : ZMod 3) * m)
    rw [Int.cast_mul, mul_assoc]

private def tensorDetector : (⋀[R]^1 ℤ) ⊗[R] Q →ₗ[R] Q :=
  TensorProduct.lift (multiplication.comp (exteriorPower.oneEquiv R ℤ).toLinearMap)
private def oneWedge : ⋀[R]^1 ℤ := exteriorPower.ιMulti R 1 (fun _ => (1 : ℤ))
private def oneTensor : (⋀[R]^1 ℤ) ⊗[R] Q := oneWedge ⊗ₜ[R] (1 : Q)
private def twoTensor : (⋀[R]^1 ℤ) ⊗[R] Q := (2 : R) • oneTensor

private lemma tensorDetector_one : tensorDetector oneTensor = 1 := by
  change TensorProduct.lift (multiplication.comp (exteriorPower.oneEquiv R ℤ).toLinearMap)
    (oneWedge ⊗ₜ[R] (1 : Q)) = 1
  rw [TensorProduct.lift.tmul]
  change ((exteriorPower.oneEquiv R ℤ oneWedge : ℤ) : ZMod 3) * 1 = 1
  rw [oneWedge, exteriorPower.oneEquiv_ιMulti]
  rfl

private lemma tensorDetector_two : tensorDetector twoTensor = 2 := by
  rw [twoTensor, tensorDetector.map_smul, tensorDetector_one, ground_smul]
  exact mul_one _

private lemma tensorDetector_zero : tensorDetector (0 : (⋀[R]^1 ℤ) ⊗[R] Q) = 0 :=
  tensorDetector.map_zero

private lemma oneTensor_nonzero : oneTensor ≠ 0 := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0)
    (tensorDetector_one.symm.trans ((congrArg tensorDetector h).trans tensorDetector_zero))

private lemma twoTensor_nonzero : twoTensor ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 3) ≠ 0)
    (tensorDetector_two.symm.trans ((congrArg tensorDetector h).trans tensorDetector_zero))

private lemma twoTensor_ne_one : twoTensor ≠ oneTensor := by
  intro h
  exact (by decide : (2 : ZMod 3) ≠ 1)
    (tensorDetector_two.symm.trans ((congrArg tensorDetector h).trans tensorDetector_one))

private def degreeOneIso : C.homology 1 ≅ ModuleCat.of R ((⋀[R]^1 ℤ) ⊗[R] Q) :=
  rightCoefficientHomologyIsoTensorOfAbelian R ℤ N generator_smul 1
private def oneClass : C.homology 1 := degreeOneIso.inv oneTensor
private def twoClass : C.homology 1 := degreeOneIso.inv twoTensor
private def detector (z : C.homology 1) : Q := tensorDetector (degreeOneIso.hom z)

private lemma coordinates_one : degreeOneIso.hom oneClass = oneTensor :=
  degreeOneIso.toLinearEquiv.apply_symm_apply oneTensor
private lemma coordinates_two : degreeOneIso.hom twoClass = twoTensor :=
  degreeOneIso.toLinearEquiv.apply_symm_apply twoTensor

private lemma oneClass_native :
    oneClass = (HomologicalComplex.zeroDifferentialClassMap C 1
      (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R ℤ N generator_smul)).hom
        oneTensor := by
  rw [rightCoefficientClassMap_eq_inv_of_abelian]
  rfl

private lemma detector_one : detector oneClass = 1 := by
  rw [detector, coordinates_one, tensorDetector_one]
private lemma detector_two : detector twoClass = 2 := by
  rw [detector, coordinates_two, tensorDetector_two]
private lemma oneClass_nonzero : oneClass ≠ 0 := by
  intro h
  exact oneTensor_nonzero
    (coordinates_one.symm.trans
      ((congrArg degreeOneIso.hom h).trans degreeOneIso.toLinearEquiv.map_zero))
private lemma twoClass_nonzero : twoClass ≠ 0 := by
  intro h
  exact twoTensor_nonzero
    (coordinates_two.symm.trans
      ((congrArg degreeOneIso.hom h).trans degreeOneIso.toLinearEquiv.map_zero))
private lemma twoClass_ne_one : twoClass ≠ oneClass := by
  intro h
  exact twoTensor_ne_one
    (coordinates_two.symm.trans ((congrArg degreeOneIso.hom h).trans coordinates_one))

private def twice : N ⟶ N := (2 : R) • 𝟙 N
private def coefficientChainMap : C ⟶ C :=
  coefficientComplexMap R ℤ Q (rightCoefficientsMap R ℤ twice)
private lemma coefficientChainMap_one : (coefficientChainMap.f 1).hom oneTensor = twoTensor := by
  rw [coefficientChainMap, coefficientComplexMap_f]
  change TensorProduct.map LinearMap.id (rightCoefficientsMap R ℤ twice).toLinearMap
    (oneWedge ⊗ₜ[R] (1 : Q)) = twoTensor
  rw [TensorProduct.map_tmul]
  change oneWedge ⊗ₜ[R] ((2 : R) • (1 : Q)) = twoTensor
  rw [TensorProduct.tmul_smul]
  rfl

private lemma coefficient_homology_one :
    (HomologicalComplex.homologyMap coefficientChainMap 1).hom oneClass = twoClass := by
  apply degreeOneIso.toLinearEquiv.injective
  have h := congrArg (fun f => f.hom oneClass)
    (HomologicalComplex.zeroDifferentialHomologyIso_naturality coefficientChainMap 1
      (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R ℤ N generator_smul)
      (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R ℤ N generator_smul))
  change degreeOneIso.hom ((HomologicalComplex.homologyMap coefficientChainMap 1).hom oneClass) =
    (coefficientChainMap.f 1).hom (degreeOneIso.hom oneClass) at h
  rw [coordinates_one, coefficientChainMap_one] at h
  exact h.trans coordinates_two.symm

private def dilation : ℤ →ₗ⁅R⁆ ℤ where
  toLinearMap := (2 : R) • LinearMap.id
  map_lie' := by
    intro x y
    have hb (a b : ℤ) : ⁅a, b⁆ = 0 := (inferInstance : IsLieAbelian ℤ).trivial a b
    simp only [hb, map_zero]

private def coefficientIdentityAlong :
    N →ₛₗ[((UniversalEnvelopingAlgebra.map R dilation).toRingHom).op] N where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' a m := by
    change coefficientRingMap (UniversalEnvelopingAlgebra.augmentation R ℤ (unop a)) * m =
      coefficientRingMap (UniversalEnvelopingAlgebra.augmentation R ℤ
        (UniversalEnvelopingAlgebra.map R dilation (unop a))) * m
    have h := congrArg (fun f : U →ₐ[R] R => f (unop a))
      (UniversalEnvelopingAlgebra.augmentation_naturality R dilation)
    exact congrArg (fun r : R => coefficientRingMap r * m) h.symm

private def dilationChainMap : C ⟶ C :=
  rightEnvelopingCoefficientLieComplexMap R ℤ dilation coefficientIdentityAlong

private lemma dilation_one_wedge : exteriorPower.map 1 dilation.toLinearMap oneWedge =
    (2 : R) • oneWedge := by
  apply (exteriorPower.oneEquiv R ℤ).injective
  rw [oneWedge, exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_ιMulti,
    map_smul, exteriorPower.oneEquiv_ιMulti]
  rfl

private lemma dilationChainMap_one : (dilationChainMap.f 1).hom oneTensor = twoTensor := by
  rw [dilationChainMap, rightEnvelopingCoefficientLieComplexMap_f_tmul, dilation_one_wedge]
  change ((2 : R) • oneWedge) ⊗ₜ[R] (1 : Q) = twoTensor
  rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rfl

private lemma dilation_homology_one :
    (HomologicalComplex.homologyMap dilationChainMap 1).hom oneClass = twoClass := by
  apply degreeOneIso.toLinearEquiv.injective
  have h := congrArg (fun f => f.hom oneClass)
    (HomologicalComplex.zeroDifferentialHomologyIso_naturality dilationChainMap 1
      (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R ℤ N generator_smul)
      (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R ℤ N generator_smul))
  change degreeOneIso.hom ((HomologicalComplex.homologyMap dilationChainMap 1).hom oneClass) =
    (dilationChainMap.f 1).hom (degreeOneIso.hom oneClass) at h
  rw [coordinates_one, dilationChainMap_one] at h
  exact h.trans coordinates_two.symm

private abbrev T :=
  ((ModuleCat.BalancedTensor.functor R U N : ModuleCat.{0} U ⥤ ModuleCat.{0} R).leftDerived 1).obj
    (liftedEnvelopingTrivial.{0, 0, 0} R ℤ)
private def torIso : C.homology 1 ≅ T :=
  projectiveRightCoefficientHomologyIsoTorAt.{0, 0, 0, 0} R ℤ N 1
private def torOne : T := torIso.hom oneClass
private def torTwo : T := torIso.hom twoClass
private def torDetector (z : T) : Q := detector (torIso.inv z)

private lemma torDetector_one : torDetector torOne = 1 := by
  change detector (torIso.toLinearEquiv.symm (torIso.toLinearEquiv oneClass)) = 1
  rw [LinearEquiv.symm_apply_apply]
  exact detector_one
private lemma torDetector_two : torDetector torTwo = 2 := by
  change detector (torIso.toLinearEquiv.symm (torIso.toLinearEquiv twoClass)) = 2
  rw [LinearEquiv.symm_apply_apply]
  exact detector_two
private lemma torOne_nonzero : torOne ≠ 0 := by
  intro h
  exact oneClass_nonzero
    (torIso.toLinearEquiv.injective (h.trans torIso.toLinearEquiv.map_zero.symm))
private lemma torTwo_nonzero : torTwo ≠ 0 := by
  intro h
  exact twoClass_nonzero
    (torIso.toLinearEquiv.injective (h.trans torIso.toLinearEquiv.map_zero.symm))
private lemma torTwo_ne_one : torTwo ≠ torOne := by
  intro h
  exact twoClass_ne_one (torIso.toLinearEquiv.injective h)

private def torCoefficientTwice : T ⟶ T :=
  (ModuleCat.BalancedTensor.groundCoefficientDerivedMap R twice 1).app
    (liftedEnvelopingTrivial.{0, 0, 0} R ℤ)
private lemma torCoefficientTwice_one : torCoefficientTwice.hom torOne = torTwo := by
  have h := congrArg (fun f => f.hom oneClass)
    (projectiveRightCoefficientHomologyIsoTorAt_coefficient_naturality.{0, 0, 0, 0} R ℤ twice 1)
  change torIso.hom ((HomologicalComplex.homologyMap coefficientChainMap 1).hom oneClass) =
    torCoefficientTwice.hom torOne at h
  rw [coefficient_homology_one] at h
  exact h.symm

private def torDilation : T ⟶ T :=
  ((ModuleCat.BalancedTensor.functor R U N : ModuleCat.{0} U ⥤ ModuleCat.{0} R).leftDerived 1).map
      (liftedEnvelopingTrivialLieMap.{0, 0, 0, 0} R ℤ dilation) ≫
    (ModuleCat.BalancedTensor.derivedAlongSquare R (UniversalEnvelopingAlgebra.map R dilation)
      (rightCoefficientGroundMap R ℤ dilation coefficientIdentityAlong)
      (fun a m => coefficientIdentityAlong.map_smulₛₗ (op a) m) 1).app
        (liftedEnvelopingTrivial.{0, 0, 0} R ℤ)
private lemma torDilation_one : torDilation.hom torOne = torTwo := by
  have h := congrArg (fun f => f.hom oneClass)
    (projectiveRightCoefficientHomologyIsoTorAt_lie_naturality.{0, 0, 0, 0}
      R ℤ dilation N N coefficientIdentityAlong 1)
  change torIso.hom ((HomologicalComplex.homologyMap dilationChainMap 1).hom oneClass) =
    torDilation.hom torOne at h
  rw [dilation_homology_one] at h
  exact h.symm

example : Module.Projective R ℤ ∧ ¬ Module.Free R ℤ := ⟨inferInstance, notFree⟩
example : ((0, 1) : R) ≠ 0 ∧ ∀ z : ℤ, ((0, 1) : R) • z = 0 := by
  refine ⟨by decide, ?_⟩
  intro z
  rfl
example : ∀ (x : ℤ) (m : N), op (UniversalEnvelopingAlgebra.ι R x) • m = 0 := generator_smul
example : Function.Injective triple := triple_injective
example : groundTensor ≠ 0 ∧ triple.rTensor Q groundTensor = 0 :=
  ⟨groundTensor_nonzero, groundTensor_triple⟩
example : ¬ Module.Flat R Q := coefficient_notFlat
example (i j : ℕ) : C.d i j = 0 :=
  rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R ℤ N generator_smul i j
example : tensorDetector oneTensor = 1 ∧ oneTensor ≠ 0 :=
  ⟨tensorDetector_one, oneTensor_nonzero⟩
example : tensorDetector twoTensor = 2 ∧ twoTensor ≠ oneTensor ∧ twoTensor ≠ 0 :=
  ⟨tensorDetector_two, twoTensor_ne_one, twoTensor_nonzero⟩
example : oneClass = (HomologicalComplex.zeroDifferentialClassMap C 1
    (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R ℤ N generator_smul)).hom oneTensor :=
  oneClass_native
example : detector oneClass = 1 ∧ oneClass ≠ 0 := ⟨detector_one, oneClass_nonzero⟩
example : detector twoClass = 2 ∧ twoClass ≠ oneClass ∧ twoClass ≠ 0 :=
  ⟨detector_two, twoClass_ne_one, twoClass_nonzero⟩
example : (coefficientChainMap.f 1).hom oneTensor = twoTensor := coefficientChainMap_one
example : (HomologicalComplex.homologyMap coefficientChainMap 1).hom oneClass = twoClass :=
  coefficient_homology_one
example : (dilationChainMap.f 1).hom oneTensor = twoTensor := dilationChainMap_one
example : (HomologicalComplex.homologyMap dilationChainMap 1).hom oneClass = twoClass :=
  dilation_homology_one
example : torDetector torOne = 1 ∧ torOne ≠ 0 := ⟨torDetector_one, torOne_nonzero⟩
example : torDetector torTwo = 2 ∧ torTwo ≠ torOne ∧ torTwo ≠ 0 :=
  ⟨torDetector_two, torTwo_ne_one, torTwo_nonzero⟩
example : torCoefficientTwice.hom torOne = torTwo := torCoefficientTwice_one
example : torDilation.hom torOne = torTwo := torDilation_one
example : torDilation.hom torOne ≠ 0 := by rw [torDilation_one]; exact torTwo_nonzero
example : torDilation.hom torOne ≠ torOne := by rw [torDilation_one]; exact torTwo_ne_one
example (n : ℕ) : ModuleCat.of R ((⋀[R]^n ℤ) ⊗[R] Q) ≅ rightEnvelopingTor R ℤ N n :=
  abelianExteriorTensorIsoTorOfProjective R ℤ N generator_smul n

example (S : ShortComplex (ModuleCat.{0} Uᵐᵒᵖ)) (hS : S.ShortExact) :
    (projectiveRightCoefficientSequence R ℤ S).ShortExact :=
  projectiveRightCoefficientSequence_shortExact R ℤ S hS

example (S : ShortComplex (ModuleCat.{0} Uᵐᵒᵖ)) (hS : S.ShortExact) (n : ℕ) :
    ((projectiveRightCoefficientSequence R ℤ S).map
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n)).Exact :=
  projectiveRightCoefficientHomology_exact_middle R ℤ S hS n

end MathlibExtTest.ProjectiveNonflatRightTensor
