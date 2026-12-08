/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieConnectingIso
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieHomologyNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientConnectingOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroTrivial
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonzero torsion connecting map under Lie negation

The integral Lie algebra underlying ZMod 4 acts on torsion pairs by (a,b) ↦ (xb,0). Lie
negation, negation of the first coefficient coordinate and the identity quotient map form a
commuting diagram of equivalences. The induced H₁ map negates the quotient generator. The
connecting value is −1 before transport and 1 after transport; these values are distinct in ZMod
4. The target extension hypotheses follow from the source hypotheses.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace TorsionLieSignConnectingTests

private abbrev L := ZMod 4
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev T := TrivialLieModule ℤ L (ZMod 4)
private abbrev N := ULift.{0} (ZMod 4 × ZMod 4)
private def tEquiv : T ≃ₗ[ℤ] ZMod 4 := TrivialLieModule.equiv ℤ L (ZMod 4)
private def oneT : T := tEquiv.symm 1

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L N where
  bracket x n := ULift.up (x * n.down.2, 0)
  add_lie x y n := by apply ULift.ext; ext <;> dsimp <;> ring
  lie_add x n m := by apply ULift.ext; ext <;> dsimp <;> ring
  leibniz_lie x y n := by apply ULift.ext; ext <;> simp [bracket_zero]

local instance : LieModule ℤ L N where
  smul_lie r x n := by
    apply ULift.ext
    change (((r • x : ZMod 4) * n.down.2), 0) = r • (x * n.down.2, 0)
    ext <;> simp only [zsmul_eq_mul] <;> ring
  lie_smul r x n := by
    apply ULift.ext
    change (x * (r • n.down.2), 0) = r • (x * n.down.2, 0)
    ext <;> simp only [zsmul_eq_mul] <;> ring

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

private def retraction : N →ₗ[ℤ] T where
  toFun n := tEquiv.symm n.down.1
  map_add' n m := tEquiv.symm.map_add _ _
  map_smul' r n := tEquiv.symm.map_smul _ _

private def section : T →ₗ[ℤ] N where
  toFun q := ULift.up (0, tEquiv q)
  map_add' a b := by apply ULift.ext; ext <;> simp only [map_add]
  map_smul' r a := by apply ULift.ext; ext <;> simp only [map_smul, smul_zero]

private theorem zero : quotient.comp inclusion = 0 := by
  ext q
  change tEquiv.symm 0 = 0
  exact map_zero _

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
  Or.inr (Or.inr ⟨splitting⟩)

private def lieNegation : L ≃ₗ⁅ℤ⁆ L where
  toLieHom :=
    { toLinearMap := -LinearMap.id
      map_lie' x y := by rw [bracket_zero, bracket_zero, map_zero] }
  invFun := Neg.neg
  left_inv x := neg_neg x
  right_inv x := neg_neg x

private def firstNegation : T ≃ₗ[ℤ] T where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv a := neg_neg a
  right_inv a := neg_neg a
  map_add' a b := by simp only [neg_add_rev, add_comm]
  map_smul' r a := by rw [smul_neg]

private def middleNegation : N ≃ₗ[ℤ] N where
  toFun n := ULift.up (-n.down.1, n.down.2)
  invFun n := ULift.up (-n.down.1, n.down.2)
  left_inv n := by apply ULift.ext; ext <;> simp
  right_inv n := by apply ULift.ext; ext <;> simp
  map_add' n m := by apply ULift.ext; ext <;> simp [neg_add_rev, add_comm]
  map_smul' r n := by apply ULift.ext; ext <;> simp [smul_neg]

private def quotientIdentity : T ≃ₗ[ℤ] T := LinearEquiv.refl ℤ T

private theorem first_equivariant (x : L) (a : T) :
    firstNegation ⁅x, a⁆ = ⁅lieNegation x, firstNegation a⁆ := by
  rw [trivial_lie_zero, trivial_lie_zero, map_zero]

private theorem middle_equivariant (x : L) (n : N) :
    middleNegation ⁅x, n⁆ = ⁅lieNegation x, middleNegation n⁆ := by
  apply ULift.ext
  change (-(x * n.down.2), 0) = ((-x) * n.down.2, 0)
  simp only [neg_mul]

private theorem quotient_equivariant (x : L) (a : T) :
    quotientIdentity ⁅x, a⁆ = ⁅lieNegation x, quotientIdentity a⁆ := by
  rw [trivial_lie_zero, trivial_lie_zero, map_zero]

private theorem first_square : middleNegation.toLinearMap.comp inclusion.toLinearMap =
    inclusion.toLinearMap.comp firstNegation.toLinearMap := by
  ext a
  apply ULift.ext
  ext <;> simp [middleNegation, inclusion, firstNegation]

private theorem quotient_square : quotientIdentity.toLinearMap.comp quotient.toLinearMap =
    quotient.toLinearMap.comp middleNegation.toLinearMap := by
  ext n
  rfl

private def generatorClass : (coefficientComplex ℤ L T).homology 1 :=
  CoefficientHomologyOne.classOf ℤ L T (1 : L) oneT (trivial_lie_zero _ _)
private def δ := CoefficientSequence.connecting ℤ L inclusion quotient zero
  exactSequence tensorHypothesis 0
private def readFirst : (coefficientComplex ℤ L T).homology 0 ≃ₗ[ℤ] ZMod 4 :=
  CoefficientHomologyZero.trivialActionEquiv ℤ L T ≪≫ₗ tEquiv
private def nativeQuotientIso := CoefficientLieMap.homologyIso ℤ lieNegation quotientIdentity
  quotient_equivariant 1
private def nativeFirstIso := CoefficientLieMap.homologyIso ℤ lieNegation firstNegation
  first_equivariant 0

private theorem connecting_generator :
    δ generatorClass = -CoefficientHomologyZero.classOf ℤ L T oneT := by
  have ha : inclusion oneT = ⁅(1 : L), section oneT⁆ := by
    apply ULift.ext
    ext <;> norm_num [inclusion, section, oneT, tEquiv]
  have h := CoefficientSequence.connecting_classOf_preimage ℤ L inclusion quotient zero
    exactSequence tensorHypothesis (1 : L) (section oneT) oneT ha
  have hq : quotient (section oneT) = oneT := tEquiv.symm_apply_apply oneT
  simpa only [hq] using h

private theorem readFirst_original : readFirst (δ generatorClass) = -1 := by
  rw [connecting_generator, map_neg]
  change -(tEquiv (CoefficientHomologyZero.trivialActionEquiv ℤ L T
    (CoefficientHomologyZero.classOf ℤ L T oneT))) = -1
  rw [CoefficientHomologyZero.trivialActionEquiv_classOf]
  exact congrArg Neg.neg (tEquiv.apply_symm_apply 1)

private theorem native_generator_negation : nativeQuotientIso.hom generatorClass = -generatorClass := by
  rw [CoefficientLieMap.classOf_one_naturality]
  change CoefficientHomologyOne.classMap ℤ L T
    (CoefficientHomologyOne.pureCycle ℤ L T (-1 : L) oneT _) =
      -CoefficientHomologyOne.classMap ℤ L T (CoefficientHomologyOne.pureCycle ℤ L T (1 : L) oneT _)
  rw [← map_neg]
  congr 1
  apply Subtype.ext
  rw [TensorProduct.neg_tmul]

private theorem connecting_iso_square : δ ≫ nativeFirstIso.hom = nativeQuotientIso.hom ≫ δ :=
  CoefficientLieMap.connectingIso_naturality ℤ lieNegation inclusion quotient zero inclusion quotient
    firstNegation middleNegation quotientIdentity first_equivariant middle_equivariant quotient_equivariant
    first_square quotient_square exactSequence tensorHypothesis 0

private theorem readFirst_transported : readFirst (δ (nativeQuotientIso.hom generatorClass)) = 1 := by
  rw [native_generator_negation, map_neg, map_neg, readFirst_original, neg_neg]

example : lieNegation (1 : L) = -1 := rfl

example : middleNegation ⁅(1 : L), section oneT⁆ ≠ ⁅(1 : L), middleNegation (section oneT)⁆ := by
  intro h
  have h₁ := congrArg (fun n : N => n.down.1) h
  norm_num [middleNegation, section, oneT, tEquiv] at h₁

example : nativeQuotientIso.hom generatorClass = -generatorClass := native_generator_negation

example : readFirst (δ generatorClass) = -1 := readFirst_original

example : readFirst (δ (nativeQuotientIso.hom generatorClass)) = 1 := readFirst_transported

example : δ (nativeQuotientIso.hom generatorClass) ≠ δ generatorClass := by
  intro h
  have h' := congrArg readFirst h
  rw [readFirst_transported, readFirst_original] at h'
  norm_num at h'

example : δ (nativeQuotientIso.hom generatorClass) ≠ 0 := by
  intro h
  have h' := congrArg readFirst h
  rw [readFirst_transported, map_zero] at h'
  norm_num at h'

example : readFirst (nativeFirstIso.hom (δ generatorClass)) = 1 := by
  have h := congrArg (fun φ => readFirst (φ generatorClass)) connecting_iso_square
  exact h.trans readFirst_transported

example : nativeQuotientIso.inv (nativeQuotientIso.hom generatorClass) = generatorClass :=
  nativeQuotientIso.toLinearEquiv.symm_apply_apply generatorClass

example : (2 : ℤ) • δ (nativeQuotientIso.hom generatorClass) ≠ 0 := by
  intro h
  have h' := congrArg readFirst h
  rw [map_smul, readFirst_transported, map_zero] at h'
  norm_num [zsmul_eq_mul] at h'

end TorsionLieSignConnectingTests
