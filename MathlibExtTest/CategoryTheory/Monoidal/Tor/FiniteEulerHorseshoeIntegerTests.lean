/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerHorseshoe
import MathlibExt.Algebra.Homology.ChainComplex.FiniteLengthEulerShortExact
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
public meta import Lean.Elab.Tactic.Omega

/-!
# Nonsplit integer horseshoes with nonflat coefficients

The actual regular-module sequence ℤ --×2--> ℤ → ℤ/2ℤ is nonsplit. Its quotient unit is
formed by the given projection and detected by reduction modulo two. Tensor coefficients
are ZMod 6ᵐᵒᵖ, a nonflat integral module, and the literal tensor of two units is detected by
its native unitor.

A trivial resolution of the left endpoint and the native two-term resolution of the right
endpoint construct a horseshoe. Their finite tensor terms give Euler invariants ℓ(ZMod 6)
and zero. The middle invariant is their sum and is positive. The generic bounded-complex
short-exact law is also consumed on the actual horseshoe row, independently of tensor
flatness.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteEulerHorseshoeIntegerTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev A₂ := (ZMod 2)ᵐᵒᵖ
private abbrev cast₆ : R →+* A := (Int.castRingHom (ZMod 6)).op
private abbrev cast₂ : R →+* A₂ := (Int.castRingHom (ZMod 2)).op
private instance : Algebra R A := cast₆.toAlgebra
private instance : Module R A := Algebra.toModule
private instance : Algebra R A₂ := cast₂.toAlgebra
private instance : Module R A₂ := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev M : C := ModuleCat.of R A
private abbrev parity : C := ModuleCat.of R A₂
local instance : Module R M := M.isModule
private abbrev regular : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev S : ShortComplex C := ModuleCat.RegularElement.sequence.{0, 0} ℤ 2
private theorem two_regular : IsLeftRegular (2 : ℤ) :=
  (IsRegular.of_ne_zero (by decide : (2 : ℤ) ≠ 0)).left
private theorem hS : S.ShortExact :=
  ModuleCat.RegularElement.sequence_shortExact.{0, 0} ℤ 2 two_regular
private abbrev oneRegular : regular := ULift.up (op (1 : ℤ))
private abbrev oneM : M := op (1 : ZMod 6)
private abbrev quotientUnit : S.X₃ := S.g.hom oneRegular

private def parityReduction : regular ⟶ parity := ModuleCat.ofHom
  { toFun x := cast₂ x.down
    map_add' x y := cast₂.map_add x.down y.down
    map_smul' r x := by
      change cast₂ (r * x.down) = cast₂ r * cast₂ x.down
      exact cast₂.map_mul r x.down }

private lemma parity_zero : S.f ≫ parityReduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change cast₂ (x.down * op (2 : ℤ)) = 0
  rw [map_mul]
  have h : cast₂ (op (2 : ℤ)) = 0 := by decide
  rw [h, mul_zero]

private def quotientParity : S.X₃ ⟶ parity := cokernel.desc S.f parityReduction parity_zero
private lemma quotient_unit_value : quotientParity.hom quotientUnit = op (1 : ZMod 2) := by
  have h := congrArg (fun f : regular ⟶ parity => f.hom oneRegular)
    (cokernel.π_desc S.f parityReduction parity_zero)
  exact h

private lemma quotientUnit_ne_zero : quotientUnit ≠ 0 := by
  intro h
  have hz := (congrArg (fun x : S.X₃ => quotientParity.hom x) h).trans
    quotientParity.hom.map_zero
  exact (by decide : op (1 : ZMod 2) ≠ 0) (quotient_unit_value.symm.trans hz)

private lemma quotient_two_zero : (op (2 : ℤ) : R) • quotientUnit = 0 := by
  have hf : S.f.hom oneRegular = (op (2 : ℤ) : R) • oneRegular := by
    apply ULift.ext
    change op (1 : ℤ) * op (2 : ℤ) = op (2 : ℤ) * op (1 : ℤ)
    exact mul_comm _ _
  have hz := congrArg (fun f : regular ⟶ S.X₃ => f.hom oneRegular) S.zero
  change S.g.hom (S.f.hom oneRegular) = 0 at hz
  rw [hf, S.g.hom.map_smul] at hz
  exact hz

private theorem sequence_nonsplit : ¬ Nonempty S.Splitting := by
  rintro ⟨s⟩
  let x : regular := s.s.hom quotientUnit
  have hx : (op (2 : ℤ) : R) • x = 0 :=
    (s.s.hom.map_smul (op (2 : ℤ)) quotientUnit).symm.trans
      ((congrArg s.s.hom quotient_two_zero).trans s.s.hom.map_zero)
  have : Module.Flat R regular := inferInstance
  have hr : IsRegular (op (2 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hx0 : x = 0 := Module.Flat.isSMulRegular_of_isRegular (M := regular) hr
    (hx.trans (smul_zero (op (2 : ℤ))).symm)
  have hsection := congrArg (fun f : S.X₃ ⟶ S.X₃ => f.hom quotientUnit) s.s_g
  change S.g.hom x = quotientUnit at hsection
  have hz := (congrArg S.g.hom hx0).trans S.g.hom.map_zero
  exact quotientUnit_ne_zero (hsection.symm.trans hz)

private abbrev P₁ : ProjectiveResolution S.X₁ := ProjectiveResolution.self regular
private abbrev P₃ : ProjectiveResolution S.X₃ :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 two_regular
private abbrev H := ProjectiveResolution.horseshoe hS P₁ P₃
private abbrev F : C ⥤ C := (tensoringLeft C).obj M
private abbrev tensorSource : F.obj regular := oneM ⊗ₜ[R] oneRegular

private def regularIso : regular ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def termIso : F.obj regular ≅ M :=
  F.mapIso regularIso ≪≫ (TensorProduct.rid R A).toModuleIso
private lemma tensor_unit_value : termIso.hom.hom tensorSource = oneM := by
  change TensorProduct.rid R A
    (TensorProduct.map LinearMap.id
      (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (oneM ⊗ₜ[R] oneRegular)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  exact one_smul R oneM

private theorem coefficient_finiteLength : IsFiniteLength R M :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
private theorem bound₁ (j : ℕ) (hj : 2 ≤ j) : IsZero (P₁.complex.X j) := by
  change IsZero (((ChainComplex.single₀ C).obj regular).X j)
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 regular j (by omega)
private theorem bound₃ (j : ℕ) (hj : 2 ≤ j) : IsZero (P₃.complex.X j) :=
  ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 0}
    ℤ 2 two_regular j (by omega)

private theorem terms₁ (j : ℕ) (hj : j < 2) : IsFiniteLength R (F.obj (P₁.complex.X j)) := by
  have he : j = 0 ∨ j = 1 := by omega
  rcases he with rfl | rfl
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength
  · have hz : IsZero (P₁.complex.X 1) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 regular 1 (by decide)
    have : Subsingleton (F.obj (P₁.complex.X 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (F.map_isZero hz)
    exact IsFiniteLength.of_subsingleton
private theorem terms₃ (j : ℕ) (hj : j < 2) : IsFiniteLength R (F.obj (P₃.complex.X j)) := by
  have he : j = 0 ∨ j = 1 := by omega
  rcases he with rfl | rfl
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength

private abbrev data₁ := FiniteTorData.ofResolution R M P₁ 2 bound₁ terms₁
private abbrev data₃ := FiniteTorData.ofResolution R M P₃ 2 bound₃ terms₃
private abbrev data₂ := FiniteTorData.ofHorseshoe R M hS P₁ P₃ 2 bound₁ bound₃ terms₁ terms₃

private lemma left_euler : torEulerCharacteristic R data₁ = (Module.length R M).toNat := by
  have h := FiniteTorData.euler_eq_tensorTerms R M P₁ 2 bound₁ terms₁
  have h₀ : Module.length R (F.obj (P₁.complex.X 0)) = Module.length R M :=
    termIso.toLinearEquiv.length_eq
  have hz : IsZero (F.obj (P₁.complex.X 1)) := F.map_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 regular 1 (by decide))
  have h₁ : Module.length R (F.obj (P₁.complex.X 1)) = 0 :=
    Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)
  exact h.trans (by simp [Finset.sum_range_succ, h₀, h₁])

private lemma right_euler : torEulerCharacteristic R data₃ = 0 := by
  have h := FiniteTorData.euler_eq_tensorTerms R M P₃ 2 bound₃ terms₃
  have h₀ : Module.length R (F.obj (P₃.complex.X 0)) = Module.length R M :=
    termIso.toLinearEquiv.length_eq
  have h₁ : Module.length R (F.obj (P₃.complex.X 1)) = Module.length R M :=
    termIso.toLinearEquiv.length_eq
  exact h.trans (by simp [Finset.sum_range_succ, h₀, h₁])

private lemma middle_euler : torEulerCharacteristic R data₂ = (Module.length R M).toNat := by
  have h := FiniteTorData.euler_horseshoe_additive R M hS P₁ P₃ 2 bound₁ bound₃ terms₁ terms₃
  rw [left_euler, right_euler, add_zero] at h
  exact h

example : ¬ Nonempty S.Splitting := sequence_nonsplit
example : quotientParity.hom quotientUnit = op (1 : ZMod 2) := quotient_unit_value
example : quotientUnit ≠ 0 := quotientUnit_ne_zero
example : termIso.hom.hom tensorSource = oneM := tensor_unit_value
example : ¬ Module.Flat R M := by
  intro h
  let : Module.Flat R M := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneM = 0 := by decide
  have hm : oneM = 0 := Module.Flat.isSMulRegular_of_isRegular (M := M) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneM ≠ 0) hm

example : torEulerCharacteristic R data₁ = (Module.length R M).toNat := left_euler
example : torEulerCharacteristic R data₃ = 0 := right_euler
example : torEulerCharacteristic R data₂ =
    torEulerCharacteristic R data₁ + torEulerCharacteristic R data₃ :=
  FiniteTorData.euler_horseshoe_additive R M hS P₁ P₃ 2 bound₁ bound₃ terms₁ terms₃
example : torEulerCharacteristic R data₂ = (Module.length R M).toNat := middle_euler
example : 0 < torEulerCharacteristic R data₂ := by
  have : Nontrivial M := nontrivial_of_ne oneM 0 (by decide : oneM ≠ 0)
  have hp : 0 < (Module.length R M).toNat :=
    ENat.toNat_pos (Module.length_pos.ne') (Module.length_ne_top_iff.mpr coefficient_finiteLength)
  rw [middle_euler]
  exact_mod_cast hp


private abbrev row : ShortComplex (ChainComplex C ℕ) := ShortComplex.mk H.i H.p H.zero
private abbrev tensorRow : ShortComplex (ChainComplex C ℕ) :=
  row.map (F.mapHomologicalComplex (ComplexShape.down ℕ))
private theorem tensorRow_shortExact : tensorRow.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  let D := row.map (HomologicalComplex.eval C (ComplexShape.down ℕ) j)
  have hd : D.ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact row).mp H.shortExact j
  have : Projective D.X₃ := P₃.projective j
  change (D.map F).ShortExact
  exact (hd.splittingOfProjective.map F).shortExact

example :
    (∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j *
      (Module.length R (tensorRow.X₂.homology j)).toNat) =
    (∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j *
      (Module.length R (tensorRow.X₁.homology j)).toNat) +
    (∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j *
      (Module.length R (tensorRow.X₃.homology j)).toNat) :=
  ChainComplex.finiteLengthEuler_shortExact tensorRow tensorRow_shortExact 2
    (fun j hj => F.map_isZero (bound₁ j hj))
    (fun j hj => F.map_isZero (bound₃ j hj)) terms₁ terms₃

end FiniteEulerHorseshoeIntegerTests
