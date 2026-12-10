/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveExtSequence
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A larger Lie universe with small nonflat coefficients

The ground ring is `ℤ × ℤ` in universe zero, the Lie carrier is a universe-one
copy of `ℤ`, and the coefficient carrier is `ZMod 3` in universe zero.
The first projection gives the Lie module's scalar action. The same actual
split maps exhibit projectivity, while the nonzero second idempotent
annihilator excludes freeness.

The coefficient action factors through the native enveloping augmentation.
Its ground nonflatness is witnessed by the injective multiplication-by-three
map and the detected tensor `1 ⊗ 1`. The inverse tensor–Hom coordinates and
coefficient doubling maps have explicit nonzero degree-one values. Thus the
projective comparison is used with a larger Lie carrier and a smaller
coefficient carrier, without restricting their universes to coincide.
-/

noncomputable section

open CategoryTheory ChevalleyEilenberg Opposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.ProjectiveLiftedLieSmallCoefficient

private abbrev R := ℤ × ℤ
private abbrev L := ULift.{1} ℤ
private instance : Algebra R L :=
  ((ULift.ringEquiv : L ≃+* ℤ).symm.toRingHom.comp (RingHom.fst ℤ ℤ)).toAlgebra
private instance : LieRing L := LieRing.ofAssociativeRing
private instance : LieAlgebra R L := LieAlgebra.ofAssociativeAlgebra

private def inclusion : L →ₗ[R] R where
  toFun z := (z.down, 0)
  map_add' _ _ := rfl
  map_smul' r z := by
    change (r.1 * z.down, 0) = (r.1 * z.down, r.2 * 0)
    simp

private def projection : R →ₗ[R] L where
  toFun r := ULift.up r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma split : projection.comp inclusion = LinearMap.id := by
  ext z
  rfl

private instance : Module.Projective R L :=
  Module.Projective.of_split inclusion projection split

private lemma notFree : ¬ Module.Free R L := by
  intro h
  letI : Module.Free R L := h
  have h0 : ((0, 1) : R) = 0 := eq_of_smul_eq_smul (α := L) (fun z => by
    apply ULift.ext
    change (0 : ℤ) * z.down = 0 * z.down
    rfl)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd h0)

private abbrev U := UniversalEnvelopingAlgebra R L

private def coefficientRingMap : R →+* ZMod 3 :=
  (Int.castRingHom (ZMod 3)).comp (RingHom.fst ℤ ℤ)

private def coefficientEnvelopingMap : U →+* ZMod 3 :=
  coefficientRingMap.comp (UniversalEnvelopingAlgebra.augmentation R L).toRingHom

private instance : Module U (ZMod 3) :=
  Module.compHom (ZMod 3) coefficientEnvelopingMap

private abbrev M : ModuleCat.{0} U := ModuleCat.of U (ZMod 3)

private lemma ground_smul (r : R) (m : M) : r • m = coefficientRingMap r * m := by
  change coefficientEnvelopingMap (algebraMap R U r) * m = coefficientRingMap r * m
  have h : UniversalEnvelopingAlgebra.augmentation R L (algebraMap R U r) = r := by
    simpa using (UniversalEnvelopingAlgebra.augmentation R L).commutes r
  rw [coefficientEnvelopingMap, RingHom.comp_apply, h]

private lemma triple_coefficient (m : M) : (3 : R) • m = 0 := by
  rw [ground_smul]
  change (3 : ZMod 3) * m = 0
  have h : (3 : ZMod 3) = 0 := by decide
  rw [h, zero_mul]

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

private def tensorWord : R ⊗[R] M := (1 : R) ⊗ₜ[R] (1 : M)

private lemma tensorWord_nonzero : tensorWord ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.lid R M) h
  rw [map_zero] at h'
  change (TensorProduct.lid R M) ((1 : R) ⊗ₜ[R] (1 : M)) = 0 at h'
  rw [TensorProduct.lid_tmul, one_smul] at h'
  exact (by decide : (1 : ZMod 3) ≠ 0) h'

private lemma tensor_triple_word : triple.rTensor M tensorWord = 0 := by
  change TensorProduct.map triple LinearMap.id ((1 : R) ⊗ₜ[R] (1 : M)) = 0
  rw [TensorProduct.map_tmul]
  change ((3 : R) • (1 : R)) ⊗ₜ[R] (1 : M) = 0
  rw [TensorProduct.smul_tmul', triple_coefficient, TensorProduct.tmul_zero]

private lemma coefficient_notFlat : ¬ Module.Flat R M := by
  intro h
  letI : Module.Flat R M := h
  have hi := Module.Flat.rTensor_preserves_injective_linearMap triple triple_injective
  exact tensorWord_nonzero
    (hi (tensor_triple_word.trans (triple.rTensor M).map_zero.symm))

private def reduceThree : L →ₗ[R] M where
  toFun z := (z.down : ZMod 3)
  map_add' x y := Int.cast_add _ _
  map_smul' r z := by
    rw [ground_smul]
    change ((r.1 * z.down : ℤ) : ZMod 3) = (r.1 : ZMod 3) * (z.down : ZMod 3)
    exact Int.cast_mul _ _

private def oneCochain : (⋀[R]^1 L) →ₗ[R] M :=
  reduceThree.comp (exteriorPower.oneEquiv R L).toLinearMap

private def oneWedge : ⋀[R]^1 L :=
  exteriorPower.ιMulti R 1 (fun _ => (ULift.up (1 : ℤ) : L))

private lemma oneCochain_value : oneCochain oneWedge = 1 := by
  change reduceThree (exteriorPower.oneEquiv R L oneWedge) = 1
  rw [oneWedge, exteriorPower.oneEquiv_ιMulti]
  rfl

private def twice : M ⟶ M := (2 : R) • 𝟙 M

example : Module.Projective R L ∧ ¬ Module.Free R L := ⟨inferInstance, notFree⟩
example : Function.Injective triple := triple_injective
example : tensorWord ≠ 0 := tensorWord_nonzero
example : triple.rTensor M tensorWord = 0 := tensor_triple_word
example : ¬ Module.Flat R M := coefficient_notFlat

example : oneCochain oneWedge = 1 := oneCochain_value

example : (envelopingHomCoordinates R L M 1).symm oneCochain
    (oneWedge ⊗ₜ[R] (1 : U)) = 1 := by
  rw [envelopingHomCoordinates_symm_tmul, oneCochain_value, one_smul]

example : (envelopingHomCoordinates R L M 1).symm oneCochain ≠ 0 := by
  intro h
  have h' := congrArg (fun f => f (oneWedge ⊗ₜ[R] (1 : U))) h
  rw [envelopingHomCoordinates_symm_tmul, oneCochain_value, one_smul] at h'
  exact (by decide : (1 : ZMod 3) ≠ 0) h'

example : (((projectiveCoefficientCochainMap R L twice).f 1).hom oneCochain) oneWedge = 2 := by
  rw [projectiveCoefficientCochainMap_f_apply_value, oneCochain_value]
  change (2 : R) • (1 : M) = 2
  rw [ground_smul]
  exact mul_one _

example (n : ℕ) : (leftCoefficientCochainComplex R L M).homology n ≅
    leftEnvelopingExt R L M n := leftCoefficientHomologyIsoExtOfProjective R L M n

example (n : ℕ) : (leftCoefficientCochainComplex R L M).homology n ≅
    ModuleCat.of R (Abelian.Ext (liftedEnvelopingTrivial.{0, 1, 0} R L)
      (liftedLeftCoefficient R L M) n) :=
  leftCoefficientHomologyIsoDerivedExtOfProjective R L M n

example (n : ℕ) : (leftCoefficientCochainComplex R L M).homology n ≅
    ((((linearCoyoneda R (ModuleCat.{1} U)).obj
      (op (liftedEnvelopingTrivial.{0, 1, 0} R L))).rightDerived n).obj
      (liftedLeftCoefficient R L M)) :=
  leftCoefficientHomologyIsoRightDerivedOfProjective R L M n

end MathlibExtTest.ProjectiveLiftedLieSmallCoefficient
