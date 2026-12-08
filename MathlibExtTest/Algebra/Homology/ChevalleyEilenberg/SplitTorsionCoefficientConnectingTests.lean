/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientConnectingOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroTrivial
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Nonzero CE connecting with torsion Lie algebra and torsion coefficients

The integral Lie algebra underlying `ZMod 4` acts on lifted torsion
pairs by `(a,b) ↦ (xb,0)`. Its coefficient extension is split as an
integral module sequence. Neither the Lie algebra nor the quotient
coefficient module is flat over the integers. Native scalar-module
splitting still earns the CE short exact sequence, and its actual
connecting map has a nonzero order-four image.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace SplitTorsionCoefficientConnectingTests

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

private def splitting :
    (CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).Splitting where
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

private def exactSequence :
    (CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).ShortExact :=
  splitting.shortExact

private def tensorHypothesis : (∀ n, Module.Flat ℤ (⋀[ℤ]^n L)) ∨ Module.Flat ℤ T ∨
    Nonempty ((CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).Splitting) :=
  Or.inr (Or.inr ⟨splitting⟩)

private abbrev CT := coefficientComplex ℤ L T
private def δ := CoefficientSequence.connecting ℤ L inclusion quotient zero
  exactSequence tensorHypothesis 0
private def generatorClass : CT.homology 1 :=
  CoefficientHomologyOne.classOf ℤ L T (1 : L) oneT (trivial_lie_zero _ _)
private def readFirst : CT.homology 0 ≃ₗ[ℤ] ZMod 4 :=
  CoefficientHomologyZero.trivialActionEquiv ℤ L T ≪≫ₗ tEquiv

private theorem connecting_generator :
    δ generatorClass = -CoefficientHomologyZero.classOf ℤ L T oneT := by
  have ha : inclusion oneT = ⁅(1 : L), section oneT⁆ := by
    apply ULift.ext
    ext <;> norm_num [inclusion, section, oneT, tEquiv]
  have h := CoefficientSequence.connecting_classOf_preimage ℤ L inclusion quotient zero
    exactSequence tensorHypothesis (1 : L) (section oneT) oneT ha
  have hq : quotient (section oneT) = oneT := tEquiv.symm_apply_apply oneT
  simpa only [hq] using h

private theorem readFirst_connecting : readFirst (δ generatorClass) = -1 := by
  rw [connecting_generator, map_neg]
  change -(tEquiv (CoefficientHomologyZero.trivialActionEquiv ℤ L T
    (CoefficientHomologyZero.classOf ℤ L T oneT))) = -1
  rw [CoefficientHomologyZero.trivialActionEquiv_classOf]
  exact congrArg Neg.neg (tEquiv.apply_symm_apply 1)

private def quadruple : ℤ →ₗ[ℤ] ℤ := (4 : ℤ) • LinearMap.id

private theorem quadruple_injective : Function.Injective quadruple := by
  intro a b h
  change 4 * a = 4 * b at h
  omega

private theorem lie_not_flat : ¬Module.Flat ℤ L := by
  intro h
  letI : Module.Flat ℤ L := h
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := L)
    quadruple quadruple_injective
  have hz : quadruple.rTensor L ((1 : ℤ) ⊗ₜ[ℤ] (1 : L)) = 0 := by
    apply (TensorProduct.lid ℤ L).injective
    norm_num [quadruple, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, zsmul_eq_mul]
  have hp := hi (hz.trans (quadruple.rTensor L).map_zero.symm)
  have h₁ := congrArg (TensorProduct.lid ℤ L) hp
  norm_num [TensorProduct.lid_tmul] at h₁

private theorem quotient_not_flat : ¬Module.Flat ℤ T := by
  intro h
  letI : Module.Flat ℤ T := h
  exact lie_not_flat (Module.Flat.of_linearEquiv tEquiv.symm)

private theorem exterior_family_not_flat : ¬∀ n, Module.Flat ℤ (⋀[ℤ]^n L) := by
  intro h
  letI : Module.Flat ℤ (⋀[ℤ]^1 L) := h 1
  exact lie_not_flat (Module.Flat.of_linearEquiv (exteriorPower.oneEquiv ℤ L).symm)

example : ¬Module.Flat ℤ L := lie_not_flat

example : ¬Module.Flat ℤ T := quotient_not_flat

example : ¬∀ n, Module.Flat ℤ (⋀[ℤ]^n L) := exterior_family_not_flat

example : ⁅(1 : L), section oneT⁆ ≠ 0 := by
  intro h
  have h₁ := congrArg (fun n : N => n.down.1) h
  norm_num [section, oneT, tEquiv] at h₁

example : readFirst (δ generatorClass) = -1 := readFirst_connecting

example : δ generatorClass ≠ 0 := by
  intro h
  have h' := congrArg readFirst h
  rw [readFirst_connecting, map_zero] at h'
  norm_num at h'

example : (2 : ℤ) • δ generatorClass ≠ 0 := by
  intro h
  have h' := congrArg readFirst h
  rw [map_smul, readFirst_connecting, map_zero] at h'
  norm_num [zsmul_eq_mul] at h'

example : (4 : ℤ) • δ generatorClass = 0 := by
  apply readFirst.injective
  rw [map_smul, readFirst_connecting, map_zero]
  norm_num [zsmul_eq_mul]

example : (4 : ℤ) • generatorClass = 0 := by
  have hq : (4 : ℤ) • oneT = 0 := by
    apply tEquiv.injective
    norm_num [oneT, zsmul_eq_mul]
  change (4 : ℤ) • CoefficientHomologyOne.classMap ℤ L T
    (CoefficientHomologyOne.pureCycle ℤ L T (1 : L) oneT _) = 0
  rw [← map_smul]
  have hp : (4 : ℤ) • CoefficientHomologyOne.pureCycle ℤ L T (1 : L) oneT
      (trivial_lie_zero _ _) = 0 := by
    apply Subtype.ext
    change (4 : ℤ) • ((1 : L) ⊗ₜ[ℤ] oneT) = 0
    rw [← TensorProduct.tmul_smul, hq, TensorProduct.tmul_zero]
  rw [hp, map_zero]

end SplitTorsionCoefficientConnectingTests
