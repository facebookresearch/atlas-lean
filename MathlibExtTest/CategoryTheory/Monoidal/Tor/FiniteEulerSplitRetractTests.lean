/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerRetract
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerTerms
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite Tor data for a nonfree coefficient retract

Over ℤᵐᵒᵖ, ZMod 6ᵐᵒᵖ is the first direct summand of ZMod 6ᵐᵒᵖ × ZMod 10ᵐᵒᵖ. The inclusion
is genuinely nonsurjective, the projection returns the actual unit, and the coefficient is
nonflat. A native trivial resolution of the regular second module constructs finite Tor data
for the middle. The retract and split-sequence APIs derive the endpoint data from it.

The native tensor unit is evaluated on a literal coefficient/unit tensor. The two endpoint
Euler values are their positive finite module lengths, and the middle value is their sum.
No desired Tor isomorphism, endpoint Tor vanishing or output length is given as a premise.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteEulerSplitRetractTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev B := (ZMod 10)ᵐᵒᵖ
private instance : Algebra R A := (Int.castRingHom (ZMod 6)).op.toAlgebra
private instance : Module R A := Algebra.toModule
private instance : Algebra R B := (Int.castRingHom (ZMod 10)).op.toAlgebra
private instance : Module R B := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev small : C := ModuleCat.of R A
private abbrev other : C := ModuleCat.of R B
private abbrev big : C := ModuleCat.of R (A × B)
private abbrev regular : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev oneSmall : small := op (1 : ZMod 6)
private abbrev oneOther : other := op (1 : ZMod 10)
private abbrev oneRegular : regular := ULift.up (op (1 : ℤ))

private def sequence : ShortComplex C :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl R A B))
    (ModuleCat.ofHom (LinearMap.snd R A B)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)
private def splitting : sequence.Splitting :=
  { r := ModuleCat.ofHom (LinearMap.fst R A B)
    s := ModuleCat.ofHom (LinearMap.inr R A B)
    f_r := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    s_g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (x.1 + 0, 0 + x.2) = x
      simp }
private def retract : Retract small big :=
  { i := sequence.f
    r := splitting.r
    retract := splitting.f_r }

private lemma inclusion_unit : retract.i.hom oneSmall = (oneSmall, 0) := rfl
private lemma projection_unit : retract.r.hom (oneSmall, 0) = oneSmall := rfl
private theorem inclusion_not_surjective : ¬ Function.Surjective retract.i := by
  intro h
  obtain ⟨x, hx⟩ := h (0, oneOther)
  have hz : (0 : other) = oneOther := congrArg Prod.snd hx
  exact (by decide : oneOther ≠ 0) hz.symm

private theorem small_finiteLength : IsFiniteLength R small := by
  let : Finite small := Finite.of_injective (fun x : small => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R small, isArtinian_of_finite (R := R) (M := small)⟩
private theorem other_finiteLength : IsFiniteLength R other := by
  let : Finite other := Finite.of_injective (fun x : other => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R other, isArtinian_of_finite (R := R) (M := other)⟩
private theorem big_finiteLength : IsFiniteLength R big := by
  apply Module.length_ne_top_iff.mp
  change Module.length R (A × B) ≠ ⊤
  rw [Module.length_prod, ENat.add_eq_top]
  exact not_or.mpr ⟨Module.length_ne_top_iff.mpr small_finiteLength,
    Module.length_ne_top_iff.mpr other_finiteLength⟩

private abbrev P : ProjectiveResolution regular := ProjectiveResolution.self regular
private theorem support (j : ℕ) (hj : 1 ≤ j) : IsZero (P.complex.X j) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 regular j (by omega)
private def regularIso : regular ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def tensorRegularIso (X : C) :
    ((tensoringLeft C).obj X).obj regular ≅ X :=
  ((tensoringLeft C).obj X).mapIso regularIso ≪≫ (TensorProduct.rid R X).toModuleIso
private abbrev unitTensor : ((tensoringLeft C).obj small).obj regular :=
  oneSmall ⊗ₜ[R] oneRegular
private lemma tensor_unit_value : (tensorRegularIso small).hom.hom unitTensor = oneSmall := by
  change TensorProduct.rid R A
    (TensorProduct.map LinearMap.id
      (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (oneSmall ⊗ₜ[R] oneRegular)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  exact one_smul R oneSmall

private theorem tensorFinite (X : C) (hX : IsFiniteLength R X) (j : ℕ) (hj : j < 1) :
    IsFiniteLength R (((tensoringLeft C).obj X).obj (P.complex.X j)) := by
  have he : j = 0 := by omega
  subst j
  exact (tensorRegularIso X).symm.toLinearEquiv.isFiniteLength hX
private def dataFor (X : C) (hX : IsFiniteLength R X) : FiniteTorData R X regular :=
  FiniteTorData.ofResolution R X P 1 support (tensorFinite X hX)
private lemma dataFor_euler (X : C) (hX : IsFiniteLength R X) :
    torEulerCharacteristic R (dataFor X hX) = (Module.length R X).toNat := by
  have h := FiniteTorData.euler_eq_tensorTerms R X P 1 support (tensorFinite X hX)
  have hl : Module.length R (((tensoringLeft C).obj X).obj (P.complex.X 0)) =
      Module.length R X := (tensorRegularIso X).toLinearEquiv.length_eq
  exact h.trans (by simp [Finset.sum_range_succ, hl])

private abbrev middleData := dataFor big big_finiteLength
private abbrev derivedSmall := FiniteTorData.ofRetract R middleData retract (Retract.refl regular)
private abbrev endpoints := FiniteTorData.splitEndpoints R splitting regular middleData

private lemma left_euler : torEulerCharacteristic R endpoints.1 = (Module.length R small).toNat :=
  (torEulerCharacteristic_eq_of_data R endpoints.1 (dataFor small small_finiteLength)).trans
    (dataFor_euler small small_finiteLength)
private lemma right_euler : torEulerCharacteristic R endpoints.2 = (Module.length R other).toNat :=
  (torEulerCharacteristic_eq_of_data R endpoints.2 (dataFor other other_finiteLength)).trans
    (dataFor_euler other other_finiteLength)


example : retract.i.hom oneSmall = (oneSmall, 0) := inclusion_unit
example : retract.r.hom (oneSmall, 0) = oneSmall := projection_unit
example : ¬ Function.Surjective retract.i := inclusion_not_surjective
example : (tensorRegularIso small).hom.hom unitTensor = oneSmall := tensor_unit_value
example : ¬ Module.Flat R small := by
  intro h
  let : Module.Flat R small := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneSmall = 0 := by decide
  have hm : oneSmall = 0 := Module.Flat.isSMulRegular_of_isRegular (M := small) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneSmall ≠ 0) hm
example : torEulerCharacteristic R derivedSmall = (Module.length R small).toNat :=
  (torEulerCharacteristic_eq_of_data R derivedSmall (dataFor small small_finiteLength)).trans
    (dataFor_euler small small_finiteLength)
example : torEulerCharacteristic R endpoints.1 = (Module.length R small).toNat := left_euler
example : torEulerCharacteristic R endpoints.2 = (Module.length R other).toNat := right_euler
example : torEulerCharacteristic R middleData =
    torEulerCharacteristic R endpoints.1 + torEulerCharacteristic R endpoints.2 :=
  FiniteTorData.euler_splitEndpoints R splitting regular middleData
example : torEulerCharacteristic R middleData =
    ((Module.length R small).toNat : ℤ) + (Module.length R other).toNat := by
  have h := FiniteTorData.euler_splitEndpoints R splitting regular middleData
  rw [left_euler, right_euler] at h
  exact h

end FiniteEulerSplitRetractTests
