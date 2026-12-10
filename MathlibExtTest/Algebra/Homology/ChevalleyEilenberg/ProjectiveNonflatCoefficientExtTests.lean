/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveExtSequence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Projective nonfree Lie coefficients with nonflat left modules

The ring `R = ℤ × ℤ` acts on the abelian Lie algebra `ℤ` through its first
projection. The maps `z ↦ (z,0)` and `(a,b) ↦ a` exhibit a direct summand of
the regular module. The nonzero idempotent `(0,1)` annihilates `ℤ`, so this
Lie module is projective and not free.

The left enveloping coefficient module is `ULift (ZMod 3)` in universe one,
with action through augmentation and the first projection. Tensoring the
injective multiplication-by-three map on `R` kills `1 ⊗ 1`, which is
detected by the tensor unit equivalence. This proves actual ground-module
nonflatness rather than inferring it from the presence of zero divisors.

The native degree-zero exterior cocycles yield distinct nonzero homology
classes. The projective Ext and derived comparisons carry those classes
to nonzero classes, and their actual coefficient naturality carries the
first class to the second under doubling.
-/

noncomputable section

open CategoryTheory ChevalleyEilenberg Opposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.ProjectiveNonflatCoefficientExt

private abbrev R := ℤ × ℤ

private instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra
private instance : LieRing ℤ := LieRing.ofAssociativeRing
private instance : LieAlgebra R ℤ := LieAlgebra.ofAssociativeAlgebra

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

private lemma split : projection.comp inclusion = LinearMap.id := by
  ext z
  rfl

private instance : Module.Projective R ℤ :=
  Module.Projective.of_split inclusion projection split

private lemma notFree : ¬ Module.Free R ℤ := by
  intro h
  letI : Module.Free R ℤ := h
  have h0 : ((0, 1) : R) = 0 := eq_of_smul_eq_smul (α := ℤ) (fun z => by
    change (0 : ℤ) * z = 0 * z
    rfl)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd h0)

private abbrev U := UniversalEnvelopingAlgebra R ℤ
private abbrev Coefficient := ULift.{1} (ZMod 3)

private def coefficientRingMap : R →+* ZMod 3 :=
  (Int.castRingHom (ZMod 3)).comp (RingHom.fst ℤ ℤ)

private def coefficientEnvelopingMap : U →+* ZMod 3 :=
  coefficientRingMap.comp (UniversalEnvelopingAlgebra.augmentation R ℤ).toRingHom

private instance : Module U Coefficient :=
  Module.compHom Coefficient coefficientEnvelopingMap

private abbrev M : ModuleCat.{1} U := ModuleCat.of U Coefficient
private def oneCoefficient : M := ULift.up (1 : ZMod 3)
private def twoCoefficient : M := ULift.up (2 : ZMod 3)

private lemma ground_smul (r : R) (m : M) :
    r • m = ULift.up (coefficientRingMap r * m.down) := by
  apply ULift.ext
  change coefficientEnvelopingMap (algebraMap R U r) * m.down =
    coefficientRingMap r * m.down
  have h : UniversalEnvelopingAlgebra.augmentation R ℤ (algebraMap R U r) = r := by
    simpa using
      (UniversalEnvelopingAlgebra.augmentation R ℤ).commutes r
  rw [coefficientEnvelopingMap, RingHom.comp_apply, h]

private lemma generator_smul (x : ℤ) (m : M) :
    UniversalEnvelopingAlgebra.ι R x • m = 0 := by
  apply ULift.ext
  change coefficientEnvelopingMap (UniversalEnvelopingAlgebra.ι R x) * m.down = 0
  rw [coefficientEnvelopingMap, RingHom.comp_apply,
    UniversalEnvelopingAlgebra.augmentation_ι, map_zero, zero_mul]

private lemma triple_coefficient (m : M) : (3 : R) • m = 0 := by
  rw [ground_smul]
  apply ULift.ext
  change (3 : ZMod 3) * m.down = 0
  have h : (3 : ZMod 3) = 0 := by decide
  rw [h, zero_mul]

private lemma double_one : (2 : R) • oneCoefficient = twoCoefficient := by
  rw [ground_smul]
  apply ULift.ext
  change (2 : ZMod 3) * 1 = 2
  exact mul_one _

private lemma one_ne_zero : oneCoefficient ≠ 0 := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0) (congrArg ULift.down h)

private lemma two_ne_zero : twoCoefficient ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 3) ≠ 0) (congrArg ULift.down h)

private lemma one_ne_two : oneCoefficient ≠ twoCoefficient := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 2) (congrArg ULift.down h)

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

private def tensorWord : R ⊗[R] M := (1 : R) ⊗ₜ[R] oneCoefficient

private lemma tensorWord_nonzero : tensorWord ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.lid R M) h
  rw [map_zero] at h'
  change (TensorProduct.lid R M) ((1 : R) ⊗ₜ[R] oneCoefficient) = 0 at h'
  rw [TensorProduct.lid_tmul, one_smul] at h'
  exact one_ne_zero h'

private lemma tensor_triple_word : triple.rTensor M tensorWord = 0 := by
  change TensorProduct.map triple LinearMap.id ((1 : R) ⊗ₜ[R] oneCoefficient) = 0
  rw [TensorProduct.map_tmul]
  change ((3 : R) • (1 : R)) ⊗ₜ[R] oneCoefficient = 0
  rw [TensorProduct.smul_tmul', triple_coefficient, TensorProduct.tmul_zero]

private lemma tensor_triple_not_injective : ¬ Function.Injective (triple.rTensor M) := by
  intro h
  exact tensorWord_nonzero
    (h (tensor_triple_word.trans (triple.rTensor M).map_zero.symm))

private lemma coefficient_notFlat : ¬ Module.Flat R M := by
  intro h
  letI : Module.Flat R M := h
  exact tensor_triple_not_injective
    (Module.Flat.rTensor_preserves_injective_linearMap triple triple_injective)

private abbrev C := leftCoefficientCochainComplex R ℤ M
private def emptyWedge : ⋀[R]^0 ℤ := exteriorPower.ιMulti R 0 Fin.elim0

private def zeroCochain (m : M) : (⋀[R]^0 ℤ) →ₗ[R] M where
  toFun x := exteriorPower.zeroEquiv R ℤ x • m
  map_add' x y := by rw [map_add, add_smul]
  map_smul' r x := by rw [map_smul, smul_smul]

private lemma zeroCochain_empty (m : M) : zeroCochain m emptyWedge = m := by
  change exteriorPower.zeroEquiv R ℤ emptyWedge • m = m
  have he : exteriorPower.zeroEquiv R ℤ emptyWedge = 1 := by simp [emptyWedge]
  rw [he, one_smul]

private lemma zeroCochain_closed (m : M) :
    leftCochainDifferential R ℤ M 0 (zeroCochain m) = 0 := by
  apply exteriorPower.linearMap_ext
  ext v
  change leftCochainDifferential R ℤ M 0 (zeroCochain m)
    (exteriorPower.ιMulti R 1 v) = 0
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    exact congrArg v (Subsingleton.elim i 0)
  rw [hv, leftCochainDifferential_zero_apply, generator_smul]

private def zeroKernel (m : M) : ((C.sc 0).g.hom).ker := by
  refine ⟨zeroCochain m, ?_⟩
  change leftCochainDifferential R ℤ M 0 (zeroCochain m) = 0
  exact zeroCochain_closed m

private def zeroClassEquiv : C.homology 0 ≃ₗ[R] ((C.sc 0).g.hom).ker :=
  (C.isoHomologyπ₀.symm ≪≫ (C.sc 0).moduleCatCyclesIso).toLinearEquiv

private def zeroClass (m : M) : C.homology 0 := zeroClassEquiv.symm (zeroKernel m)

private lemma zeroClass_value (m : M) :
    (zeroClassEquiv (zeroClass m)).val emptyWedge = m := by
  rw [zeroClass, LinearEquiv.apply_symm_apply]
  exact zeroCochain_empty m

private lemma zeroClass_injective : Function.Injective zeroClass := by
  intro m n h
  have h' := congrArg (fun z => (zeroClassEquiv z).val emptyWedge) h
  rw [zeroClass_value, zeroClass_value] at h'
  exact h'

private lemma zeroClass_zero : zeroClass (0 : M) = 0 := by
  apply zeroClassEquiv.injective
  rw [zeroClass, LinearEquiv.apply_symm_apply, map_zero]
  apply Subtype.ext
  ext x
  exact smul_zero _

private lemma zeroClass_smul (r : R) (m : M) : zeroClass (r • m) = r • zeroClass m := by
  apply zeroClassEquiv.injective
  change zeroClassEquiv (zeroClassEquiv.symm (zeroKernel (r • m))) =
    zeroClassEquiv (r • zeroClassEquiv.symm (zeroKernel m))
  rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  ext x
  exact smul_comm _ _ _

private lemma zeroClass_one_nonzero : zeroClass oneCoefficient ≠ 0 := by
  intro h
  exact one_ne_zero (zeroClass_injective (h.trans zeroClass_zero.symm))

private lemma zeroClass_two_nonzero : zeroClass twoCoefficient ≠ 0 := by
  intro h
  exact two_ne_zero (zeroClass_injective (h.trans zeroClass_zero.symm))

private lemma zeroClass_one_ne_two : zeroClass oneCoefficient ≠ zeroClass twoCoefficient := by
  intro h
  exact one_ne_two (zeroClass_injective h)

private def extClass (m : M) : leftEnvelopingExt R ℤ M 0 :=
  (leftCoefficientHomologyIsoExtOfProjective R ℤ M 0).hom (zeroClass m)

private lemma extClass_one_nonzero : extClass oneCoefficient ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoExtOfProjective R ℤ M 0).toLinearEquiv
  exact zeroClass_one_nonzero (e.injective (h.trans e.map_zero.symm))

private lemma extClass_one_ne_two : extClass oneCoefficient ≠ extClass twoCoefficient := by
  intro h
  exact zeroClass_one_ne_two
    ((leftCoefficientHomologyIsoExtOfProjective R ℤ M 0).toLinearEquiv.injective h)

private def twice : M ⟶ M := (2 : R) • 𝟙 M

private lemma cohomology_twice :
    HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 0 =
      (2 : R) • 𝟙 (C.homology 0) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{1} R) (ComplexShape.up ℕ) 0
  change F.map (projectiveCoefficientCochainMap R ℤ twice) = _
  rw [twice, projectiveCoefficientCochainMap_smul, projectiveCoefficientCochainMap_id,
    F.map_smul, F.map_id]

private lemma cohomology_twice_one :
    (HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 0).hom
      (zeroClass oneCoefficient) = zeroClass twoCoefficient := by
  rw [cohomology_twice]
  change (2 : R) • zeroClass oneCoefficient = zeroClass twoCoefficient
  exact (zeroClass_smul 2 oneCoefficient).symm.trans (congrArg zeroClass double_one)

private lemma ext_twice_one :
    ((projectiveLeftExtFunctor R ℤ 0).map twice).hom (extClass oneCoefficient) =
      extClass twoCoefficient := by
  have h := leftCoefficientHomologyIsoExtOfProjective_naturality R ℤ twice 0
  have h' := congrArg (fun f => f.hom (zeroClass oneCoefficient)) h
  change (leftCoefficientHomologyIsoExtOfProjective R ℤ M 0).hom
      ((HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 0).hom
        (zeroClass oneCoefficient)) =
    ((projectiveLeftExtFunctor R ℤ 0).map twice).hom (extClass oneCoefficient) at h'
  rw [cohomology_twice_one] at h'
  exact h'.symm

example : Module.Projective R ℤ ∧ ¬ Module.Free R ℤ := ⟨inferInstance, notFree⟩

example : ((0, 1) : R) ≠ 0 ∧ ∀ z : ℤ, ((0, 1) : R) • z = 0 := by
  constructor
  · exact (by decide : ((0, 1) : R) ≠ 0)
  · intro z
    change (0 : ℤ) * z = 0
    exact zero_mul z

example : (3 : R) • oneCoefficient = 0 ∧ oneCoefficient ≠ 0 :=
  ⟨triple_coefficient _, one_ne_zero⟩

example : Function.Injective triple := triple_injective
example : tensorWord ≠ 0 := tensorWord_nonzero
example : triple.rTensor M tensorWord = 0 := tensor_triple_word
example : ¬ Module.Flat R M := coefficient_notFlat

example (n : ℕ) : C.homology n ≅ leftEnvelopingExt R ℤ M n :=
  leftCoefficientHomologyIsoExtOfProjective R ℤ M n

example (n : ℕ) : C.homology n ≅
    ModuleCat.of R (Abelian.Ext (liftedEnvelopingTrivial.{0, 0, 1} R ℤ)
      (liftedLeftCoefficient R ℤ M) n) :=
  leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M n

example (n : ℕ) : C.homology n ≅
    ((((linearCoyoneda R (ModuleCat.{1} U)).obj
      (op (liftedEnvelopingTrivial.{0, 0, 1} R ℤ))).rightDerived n).obj
      (liftedLeftCoefficient R ℤ M)) :=
  leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M n

example : zeroClass oneCoefficient ≠ 0 := zeroClass_one_nonzero
example : zeroClass oneCoefficient ≠ zeroClass twoCoefficient := zeroClass_one_ne_two
example : extClass oneCoefficient ≠ 0 := extClass_one_nonzero
example : extClass oneCoefficient ≠ extClass twoCoefficient := extClass_one_ne_two
example : ((projectiveLeftExtFunctor R ℤ 0).map twice).hom (extClass oneCoefficient) =
    extClass twoCoefficient := ext_twice_one

example : (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 0).hom
    (zeroClass oneCoefficient) ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoDerivedExtOfProjective R ℤ M 0).toLinearEquiv
  exact zeroClass_one_nonzero (e.injective (h.trans e.map_zero.symm))

example : (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 0).hom
    (zeroClass oneCoefficient) ≠ 0 := by
  intro h
  let e := (leftCoefficientHomologyIsoRightDerivedOfProjective R ℤ M 0).toLinearEquiv
  exact zeroClass_one_nonzero (e.injective (h.trans e.map_zero.symm))

example : (((projectiveCoefficientCochainMap R ℤ twice).f 0).hom
    (zeroCochain oneCoefficient)) emptyWedge = twoCoefficient := by
  rw [projectiveCoefficientCochainMap_f_apply_value, zeroCochain_empty]
  exact double_one

example : (HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R ℤ twice) 0).hom
    (zeroClass oneCoefficient) = zeroClass twoCoefficient := cohomology_twice_one

example : (3 : R) • zeroClass twoCoefficient = 0 := by
  rw [← zeroClass_smul, triple_coefficient, zeroClass_zero]

example (S : ShortComplex (ModuleCat.{1} U)) (hS : S.ShortExact) :
    (projectiveCoefficientSequence R ℤ S).ShortExact :=
  projectiveCoefficientSequence_shortExact R ℤ S hS

example (S : ShortComplex (ModuleCat.{1} U)) (hS : S.ShortExact) (n : ℕ) :
    (S.map (projectiveLeftExtFunctor R ℤ n)).Exact :=
  projectiveCoefficientExt_exact_middle R ℤ S hS n

example (S : ShortComplex (ModuleCat.{1} U)) (hS : S.ShortExact) (n : ℕ) :
    projectiveCoefficientExtConnecting R ℤ S hS n ≫
      (projectiveLeftExtFunctor R ℤ (n + 1)).map S.f = 0 :=
  projectiveCoefficientExtConnecting_comp_outgoing R ℤ S hS n

end MathlibExtTest.ProjectiveNonflatCoefficientExt
