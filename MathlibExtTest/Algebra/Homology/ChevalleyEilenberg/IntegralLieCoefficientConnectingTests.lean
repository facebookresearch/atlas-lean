/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieConnectingPreimages
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroTrivial
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic

/-!
# Lie doubling and a nonzero integral connecting map

The integral Lie generator acts on lifted pairs by (a,b) ↦ (7b,0). Lie doubling, doubling the
first coefficient coordinate and the identity quotient map form a commuting extension diagram.
The middle coefficient map is equivariant along Lie doubling and fails equivariance along the
identity Lie map. The induced H₁ map doubles the quotient generator, and the target connecting
map has value −14 in the first coefficient H₀.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace IntegralLieCoefficientConnectingTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev T := TrivialLieModule ℤ L ℤ
private abbrev N := ULift.{0} (ℤ × ℤ)
private def tEquiv : T ≃ₗ[ℤ] ℤ := TrivialLieModule.equiv ℤ L ℤ
private def oneT : T := tEquiv.symm 1

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L N where
  bracket x n := ULift.up (7 * x * n.down.2, 0)
  add_lie x y n := by apply ULift.ext; ext <;> dsimp <;> ring
  lie_add x n m := by apply ULift.ext; ext <;> dsimp <;> ring
  leibniz_lie x y n := by apply ULift.ext; ext <;> simp [bracket_zero]

local instance : LieModule ℤ L N where
  smul_lie r x n := by apply ULift.ext; ext <;> dsimp <;> ring
  lie_smul r x n := by apply ULift.ext; ext <;> dsimp <;> ring

local instance : Module.Flat ℤ T := Module.Flat.of_linearEquiv tEquiv

private def inclusion : T →ₗ⁅ℤ,L⁆ N where
  toLinearMap :=
    { toFun a := ULift.up (tEquiv a, 0)
      map_add' a b := by apply ULift.ext; ext <;> simp only [map_add]
      map_smul' r a := by apply ULift.ext; ext <;> simp only [map_smul, smul_zero] }
  map_lie' x a := by rw [trivial_lie_zero, map_zero]; apply ULift.ext; ext <;> simp

private def quotient : N →ₗ⁅ℤ,L⁆ T where
  toLinearMap :=
    { toFun n := tEquiv.symm n.down.2
      map_add' n m := tEquiv.symm.map_add _ _
      map_smul' r n := tEquiv.symm.map_smul _ _ }
  map_lie' x n := by rw [trivial_lie_zero]; change tEquiv.symm 0 = 0; exact map_zero _

private theorem zero : quotient.comp inclusion = 0 := by
  ext q
  change tEquiv.symm 0 = 0
  exact map_zero _

private def retraction : N →ₗ[ℤ] T where
  toFun n := tEquiv.symm n.down.1
  map_add' n m := tEquiv.symm.map_add _ _
  map_smul' r n := tEquiv.symm.map_smul _ _

private def section : T →ₗ[ℤ] N where
  toFun q := ULift.up (0, tEquiv q)
  map_add' a b := by apply ULift.ext; ext <;> simp only [map_add]
  map_smul' r a := by apply ULift.ext; ext <;> simp only [map_smul, smul_zero]

private def splitting : (CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).Splitting where
  r := ModuleCat.ofHom retraction
  s := ModuleCat.ofHom section
  f_r := by ext q; exact tEquiv.symm_apply_apply q
  s_g := by ext q; exact tEquiv.symm_apply_apply q
  id := by
    ext n
    apply ULift.ext
    change (tEquiv (tEquiv.symm n.down.1), 0) +
      (0, tEquiv (tEquiv.symm n.down.2)) = n.down
    simp only [LinearEquiv.apply_symm_apply]
    ext <;> dsimp <;> simp only [add_zero, zero_add]

private def exactSequence := splitting.shortExact
private def tensorHypothesis : (∀ n, Module.Flat ℤ (⋀[ℤ]^n L)) ∨ Module.Flat ℤ T ∨
    Nonempty ((CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).Splitting) :=
  Or.inr (Or.inl inferInstance)

private def lieDoubling : L →ₗ⁅ℤ⁆ L where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' x y := by rw [bracket_zero, bracket_zero, map_zero]

private def firstDoubling : T →ₗ[ℤ] T := (2 : ℤ) • LinearMap.id
private def middleDoubling : N →ₗ[ℤ] N where
  toFun n := ULift.up (2 * n.down.1, n.down.2)
  map_add' n m := by apply ULift.ext; ext <;> dsimp <;> ring
  map_smul' r n := by apply ULift.ext; ext <;> dsimp <;> ring

private def quotientIdentity : T →ₗ[ℤ] T := LinearMap.id

private theorem first_equivariant (x : L) (a : T) :
    firstDoubling ⁅x, a⁆ = ⁅lieDoubling x, firstDoubling a⁆ := by
  rw [trivial_lie_zero, trivial_lie_zero, map_zero]

private theorem middle_equivariant (x : L) (n : N) :
    middleDoubling ⁅x, n⁆ = ⁅lieDoubling x, middleDoubling n⁆ := by
  apply ULift.ext
  change (2 * (7 * x * n.down.2), 0) = (7 * (2 * x) * n.down.2, 0)
  ext <;> dsimp <;> ring

private theorem quotient_equivariant (x : L) (a : T) :
    quotientIdentity ⁅x, a⁆ = ⁅lieDoubling x, quotientIdentity a⁆ := by
  rw [trivial_lie_zero, trivial_lie_zero, map_zero]

private theorem first_square : middleDoubling.comp inclusion.toLinearMap =
    inclusion.toLinearMap.comp firstDoubling := by
  ext a
  apply ULift.ext
  ext <;> simp [middleDoubling, inclusion, firstDoubling, smul_eq_mul]

private theorem quotient_square : quotientIdentity.comp quotient.toLinearMap =
    quotient.toLinearMap.comp middleDoubling := by
  ext n
  rfl

private def generatorClass : (coefficientComplex ℤ L T).homology 1 :=
  CoefficientHomologyOne.classOf ℤ L T 1 oneT (trivial_lie_zero _ _)
private def δ := CoefficientSequence.connecting ℤ L inclusion quotient zero
  exactSequence tensorHypothesis 0
private def readFirst : (coefficientComplex ℤ L T).homology 0 →ₗ[ℤ] ℤ :=
  tEquiv.toLinearMap.comp (CoefficientHomologyZero.trivialActionEquiv ℤ L T).toLinearMap

private theorem readFirst_class (a : T) :
    readFirst (CoefficientHomologyZero.classOf ℤ L T a) = tEquiv a := by
  rw [readFirst, LinearMap.comp_apply, CoefficientHomologyZero.trivialActionEquiv_classOf]

private theorem action_preimage : inclusion ((7 : ℤ) • oneT) = ⁅(1 : L), section oneT⁆ := by
  apply ULift.ext
  ext <;> norm_num [inclusion, section, oneT, tEquiv, smul_eq_mul]

private theorem connecting_generator :
    δ generatorClass = -CoefficientHomologyZero.classOf ℤ L T ((7 : ℤ) • oneT) := by
  have h := CoefficientSequence.connecting_classOf_preimage ℤ L inclusion quotient zero
    exactSequence tensorHypothesis 1 (section oneT) ((7 : ℤ) • oneT) action_preimage
  have hq : quotient (section oneT) = oneT := tEquiv.symm_apply_apply oneT
  simpa only [hq] using h

private def nativeQuotientMap := CoefficientLieMap.complexMap ℤ lieDoubling quotientIdentity
  quotient_equivariant
private def nativeFirstMap := CoefficientLieMap.complexMap ℤ lieDoubling firstDoubling
  first_equivariant

private theorem native_generator_doubling :
    HomologicalComplex.homologyMap nativeQuotientMap 1 generatorClass = (2 : ℤ) • generatorClass := by
  rw [CoefficientLieMap.classOf_one_naturality]
  change CoefficientHomologyOne.classMap ℤ L T
    (CoefficientHomologyOne.pureCycle ℤ L T (2 : L) oneT _) =
      (2 : ℤ) • CoefficientHomologyOne.classMap ℤ L T
        (CoefficientHomologyOne.pureCycle ℤ L T (1 : L) oneT _)
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  rw [← TensorProduct.smul_tmul']
  rfl

private theorem native_connecting_square :
    δ ≫ HomologicalComplex.homologyMap nativeFirstMap 0 =
      HomologicalComplex.homologyMap nativeQuotientMap 1 ≫ δ :=
  CoefficientLieMap.connecting_naturality ℤ lieDoubling inclusion quotient zero inclusion quotient zero
    firstDoubling middleDoubling quotientIdentity first_equivariant middle_equivariant quotient_equivariant
    first_square quotient_square exactSequence exactSequence tensorHypothesis tensorHypothesis 0

private theorem target_connecting_value :
    readFirst (δ (HomologicalComplex.homologyMap nativeQuotientMap 1 generatorClass)) = -14 := by
  rw [native_generator_doubling, map_smul, connecting_generator, map_smul,
    map_neg, readFirst_class, map_smul]
  norm_num [oneT, tEquiv, smul_eq_mul]

example : lieDoubling (1 : L) = 2 := rfl

example : middleDoubling ⁅(1 : L), section oneT⁆ ≠ ⁅(1 : L), middleDoubling (section oneT)⁆ := by
  intro h
  have h₁ := congrArg (fun n : N => n.down.1) h
  norm_num [middleDoubling, section, oneT, tEquiv] at h₁

example : HomologicalComplex.homologyMap nativeQuotientMap 1 generatorClass =
    (2 : ℤ) • generatorClass := native_generator_doubling

example : readFirst (δ generatorClass) = -7 := by
  rw [connecting_generator, map_neg, readFirst_class, map_smul]
  norm_num [oneT, tEquiv, smul_eq_mul]

example : readFirst (δ (HomologicalComplex.homologyMap nativeQuotientMap 1 generatorClass)) = -14 :=
  target_connecting_value

example : δ (HomologicalComplex.homologyMap nativeQuotientMap 1 generatorClass) ≠ 0 := by
  intro h
  have h' := congrArg readFirst h
  rw [target_connecting_value, map_zero] at h'
  norm_num at h'

example : readFirst (HomologicalComplex.homologyMap nativeFirstMap 0 (δ generatorClass)) = -14 := by
  have h := congrArg (fun φ => readFirst (φ generatorClass)) native_connecting_square
  exact h.trans target_connecting_value

example : CoefficientHomologyOne.inputHomologyMap ℤ lieDoubling quotientIdentity quotient_equivariant
    generatorClass = (2 : ℤ) • generatorClass := by
  rw [CoefficientLieMap.inputMap_one_eq_native]
  exact native_generator_doubling

end IntegralLieCoefficientConnectingTests
