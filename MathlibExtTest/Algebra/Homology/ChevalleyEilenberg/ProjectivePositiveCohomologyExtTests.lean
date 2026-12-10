/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveAbelianCoefficients
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveCoefficientNaturality
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A detected positive-degree class for a projective nonfree Lie module

Let `R = ℤ × ℤ` act on the abelian Lie algebra `ℤ` through its first
projection. Its underlying module is projective and nonfree. The left
enveloping coefficient `ZMod 3` has action through augmentation and the
same first projection, so every Lie generator acts as zero.

The actual cochain differentials vanish by the bracket-and-action formula.
Reduction modulo three gives a degree-one cochain with value one at the
unit generator. The native zero-differential homology isomorphism gives a
detected nonzero `H¹` class, without an exterior-rank or freeness argument.
Doubling carries it to the detected value two, distinct from zero and one.
The actual projective Ext and derived comparisons preserve these nonzero
classes and the coefficient naturality squares.
-/

noncomputable section

open CategoryTheory ChevalleyEilenberg Opposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.ProjectivePositiveCohomologyExt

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
private instance : Module U (ZMod 3) :=
  Module.compHom (ZMod 3) coefficientEnvelopingMap
private abbrev M : ModuleCat.{0} U := ModuleCat.of U (ZMod 3)
private abbrev C := leftCoefficientCochainComplex R ℤ M

private lemma ground_smul (r : R) (m : M) : r • m = coefficientRingMap r * m := by
  change coefficientEnvelopingMap (algebraMap R U r) * m = coefficientRingMap r * m
  have h : UniversalEnvelopingAlgebra.augmentation R ℤ (algebraMap R U r) = r := by
    simpa using (UniversalEnvelopingAlgebra.augmentation R ℤ).commutes r
  rw [coefficientEnvelopingMap, RingHom.comp_apply, h]

private lemma generator_smul (x : ℤ) (m : M) :
    UniversalEnvelopingAlgebra.ι R x • m = 0 := by
  change coefficientEnvelopingMap (UniversalEnvelopingAlgebra.ι R x) * m = 0
  rw [coefficientEnvelopingMap, RingHom.comp_apply,
    UniversalEnvelopingAlgebra.augmentation_ι, map_zero, zero_mul]

private def reduceThree : ℤ →ₗ[R] M where
  toFun z := (z : ZMod 3)
  map_add' x y := Int.cast_add _ _
  map_smul' r z := by
    rw [ground_smul]
    change ((r.1 * z : ℤ) : ZMod 3) = (r.1 : ZMod 3) * (z : ZMod 3)
    exact Int.cast_mul _ _

private def oneCochain : (⋀[R]^1 ℤ) →ₗ[R] M :=
  reduceThree.comp (exteriorPower.oneEquiv R ℤ).toLinearMap
private def oneWedge : ⋀[R]^1 ℤ := exteriorPower.ιMulti R 1 (fun _ => (1 : ℤ))

private lemma oneCochain_value : oneCochain oneWedge = 1 := by
  change reduceThree (exteriorPower.oneEquiv R ℤ oneWedge) = 1
  rw [oneWedge, exteriorPower.oneEquiv_ιMulti]
  rfl

private def degreeOneIso : C.homology 1 ≅ ModuleCat.of R ((⋀[R]^1 ℤ) →ₗ[R] M) :=
  leftCoefficientHomologyIsoHomOfAbelian R ℤ M generator_smul 1

private def oneClass : C.homology 1 := degreeOneIso.inv oneCochain
private def twoClass : C.homology 1 := degreeOneIso.inv ((2 : R) • oneCochain)
private def detector (z : C.homology 1) : M := degreeOneIso.hom z oneWedge

private lemma detector_one : detector oneClass = 1 := by
  change (degreeOneIso.toLinearEquiv
    (degreeOneIso.toLinearEquiv.symm oneCochain)) oneWedge = 1
  rw [LinearEquiv.apply_symm_apply]
  exact oneCochain_value

private lemma detector_two : detector twoClass = 2 := by
  change (degreeOneIso.toLinearEquiv
    (degreeOneIso.toLinearEquiv.symm ((2 : R) • oneCochain))) oneWedge = 2
  rw [LinearEquiv.apply_symm_apply]
  change (2 : R) • oneCochain oneWedge = 2
  rw [oneCochain_value, ground_smul]
  exact mul_one _

private lemma detector_zero : detector (0 : C.homology 1) = 0 := by
  unfold detector
  rw [map_zero, LinearMap.zero_apply]

private lemma oneClass_nonzero : oneClass ≠ 0 := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0)
    (detector_one.symm.trans ((congrArg detector h).trans detector_zero))

private lemma twoClass_nonzero : twoClass ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 3) ≠ 0)
    (detector_two.symm.trans ((congrArg detector h).trans detector_zero))

private lemma twoClass_ne_one : twoClass ≠ oneClass := by
  intro h
  exact (by decide : (2 : ZMod 3) ≠ 1)
    (detector_two.symm.trans ((congrArg detector h).trans detector_one))

private lemma twoClass_smul : twoClass = (2 : R) • oneClass :=
  degreeOneIso.toLinearEquiv.symm.map_smul 2 oneCochain

private def twice : M ⟶ M := (2 : R) • 𝟙 M

private lemma cohomology_twice :
    HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 1 =
      (2 : R) • 𝟙 (C.homology 1) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) 1
  change F.map (projectiveCoefficientCochainMap R ℤ twice) = _
  rw [twice, projectiveCoefficientCochainMap_smul, projectiveCoefficientCochainMap_id,
    F.map_smul, F.map_id]

private lemma cohomology_twice_one :
    (HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 1).hom
      oneClass = twoClass := by
  rw [cohomology_twice]
  exact twoClass_smul.symm

private def extOne : leftEnvelopingExt R ℤ M 1 :=
  (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).hom oneClass
private def extTwo : leftEnvelopingExt R ℤ M 1 :=
  (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).hom twoClass

private lemma extOne_nonzero : extOne ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).toLinearEquiv
  exact oneClass_nonzero (e.injective (h.trans e.map_zero.symm))

private lemma extTwo_nonzero : extTwo ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).toLinearEquiv
  exact twoClass_nonzero (e.injective (h.trans e.map_zero.symm))

private lemma extTwo_ne_one : extTwo ≠ extOne := by
  intro h
  exact twoClass_ne_one
    ((leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).toLinearEquiv.injective h)

private lemma ext_twice_one :
    ((projectiveLeftExtFunctor R ℤ 1).map twice).hom extOne = extTwo := by
  have h := leftCoefficientHomologyIsoExtOfProjective_naturality R ℤ twice 1
  have h' := congrArg (fun f => f.hom oneClass) h
  change (leftCoefficientHomologyIsoExtOfProjective R ℤ M 1).hom
      ((HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 1).hom
        oneClass) = ((projectiveLeftExtFunctor R ℤ 1).map twice).hom extOne at h'
  rw [cohomology_twice_one] at h'
  exact h'.symm

example : Module.Projective R ℤ ∧ ¬ Module.Free R ℤ := ⟨inferInstance, notFree⟩

example : C.d 0 1 = 0 ∧ C.d 1 2 = 0 :=
  ⟨leftCoefficientCochainComplex_d_eq_zero_of_abelian R ℤ M generator_smul 0 1,
    leftCoefficientCochainComplex_d_eq_zero_of_abelian R ℤ M generator_smul 1 2⟩

example : detector oneClass = 1 := detector_one
example : oneClass ≠ 0 := oneClass_nonzero
example : detector twoClass = 2 ∧ twoClass ≠ oneClass ∧ twoClass ≠ 0 :=
  ⟨detector_two, twoClass_ne_one, twoClass_nonzero⟩
example : extOne ≠ 0 := extOne_nonzero
example : ((projectiveLeftExtFunctor R ℤ 1).map twice).hom extOne = extTwo := ext_twice_one
example : extTwo ≠ extOne ∧ extTwo ≠ 0 := ⟨extTwo_ne_one, extTwo_nonzero⟩

example : (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).hom oneClass ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).toLinearEquiv
  exact oneClass_nonzero (e.injective (h.trans e.map_zero.symm))

example : (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).hom oneClass ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).toLinearEquiv
  exact oneClass_nonzero (e.injective (h.trans e.map_zero.symm))

example : (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).hom twoClass ≠
      (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).hom oneClass ∧
    (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).hom twoClass ≠ 0 := by
  let e := (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).toLinearEquiv
  exact ⟨fun h => twoClass_ne_one (e.injective h),
    fun h => twoClass_nonzero (e.injective (h.trans e.map_zero.symm))⟩

example : (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).hom twoClass ≠
      (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).hom oneClass ∧
    (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).hom twoClass ≠ 0 := by
  let e := (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).toLinearEquiv
  exact ⟨fun h => twoClass_ne_one (e.injective h),
    fun h => twoClass_nonzero (e.injective (h.trans e.map_zero.symm))⟩

example : ((projectiveLeftDerivedExtFunctor R ℤ 1).map twice).hom
    ((leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).hom oneClass) =
      (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).hom twoClass := by
  have h := (projectiveLeftCohomologyIsoDerivedExt R ℤ 1).hom.naturality twice
  have h' := congrArg (fun f => f.hom oneClass) h
  change (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 1).hom
      ((HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 1).hom
        oneClass) = _ at h'
  rw [cohomology_twice_one] at h'
  exact h'.symm

example : ((projectiveLeftRightDerivedFunctor R ℤ 1).map twice).hom
    ((leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).hom oneClass) =
      (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).hom twoClass := by
  have h := (projectiveLeftCohomologyIsoRightDerived R ℤ 1).hom.naturality twice
  have h' := congrArg (fun f => f.hom oneClass) h
  change (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 1).hom
      ((HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 1).hom
        oneClass) = _ at h'
  rw [cohomology_twice_one] at h'
  exact h'.symm

example (n : ℕ) : ModuleCat.of R ((⋀[R]^n ℤ) →ₗ[R] M) ≅ leftEnvelopingExt R ℤ M n :=
  abelianExteriorHomIsoExtOfProjective R ℤ M generator_smul n

end MathlibExtTest.ProjectivePositiveCohomologyExt
