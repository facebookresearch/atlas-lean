/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerConstruction
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite Tor Euler data for a nonflat coefficient modulo six

Over ℤᵐᵒᵖ, resolve the principal right quotient ℤ/6ℤ by the native regular-element
presentation. Tensoring with ZMod 6ᵐᵒᵖ kills the differential. Its zeroth and first homology
are both the coefficient module, and an actual unit tensor gives a nonzero first-homology
class. The native projective-resolution comparison transports that constructed class to Tor₁.

Finite-length tensor terms and the actual support bound construct the cutoff-two Tor data.
The two nonzero equal-length groups give Euler characteristic zero. Cutoff three gives the
same result by the general independence theorem. The unit in the presentation quotient is
also detected through its genuine reduction map. Neither Tor vanishing nor Tor length is
supplied as a premise.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteEulerTorsionTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev cast : R →+* A := (Int.castRingHom (ZMod 6)).op
private instance : Algebra R A := cast.toAlgebra
private instance : Module R A := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev M : C := ModuleCat.of R A
local instance : Module R M := M.isModule

private abbrev regular : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev multiplication : regular ⟶ regular :=
  ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 6
private abbrev N : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 6
private theorem six_regular : IsLeftRegular (6 : ℤ) :=
  (IsRegular.of_ne_zero (by decide : (6 : ℤ) ≠ 0)).left
private abbrev P : ProjectiveResolution N :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 6 six_regular
private abbrev F : C ⥤ C := (tensoringLeft C).obj M
private abbrev L : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev oneM : M := op (1 : ZMod 6)
private abbrev oneRegular : regular := ULift.up (op (1 : ℤ))

private def reduction : regular ⟶ M := ModuleCat.ofHom
  { toFun x := cast x.down
    map_add' x y := cast.map_add x.down y.down
    map_smul' r x := by
      change cast (r * x.down) = cast r * cast x.down
      exact cast.map_mul r x.down }

private lemma cast_six : cast (op (6 : ℤ)) = 0 := by decide
private lemma multiplication_reduction : multiplication ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change cast (x.down * op (6 : ℤ)) = 0
  rw [map_mul, cast_six, mul_zero]

private def quotientReduction : N ⟶ M :=
  cokernel.desc multiplication reduction multiplication_reduction
private abbrev quotientUnit : N := (cokernel.π multiplication).hom oneRegular

private lemma quotient_unit_value : quotientReduction.hom quotientUnit = oneM := by
  have h := congrArg (fun f : regular ⟶ M => f.hom oneRegular)
    (cokernel.π_desc multiplication reduction multiplication_reduction)
  change quotientReduction.hom quotientUnit = reduction.hom oneRegular at h
  exact h.trans (show reduction.hom oneRegular = oneM by rfl)

private def regularIso : regular ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def termIso : F.obj regular ≅ M :=
  F.mapIso regularIso ≪≫ (TensorProduct.rid R A).toModuleIso
private abbrev unitTerm : F.obj regular := oneM ⊗ₜ[R] oneRegular

private lemma termIso_tmul (m : M) (r : regular) :
    termIso.hom.hom (m ⊗ₜ[R] r) = r.down • m := by
  change TensorProduct.rid R A
    (TensorProduct.map LinearMap.id
      (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (m ⊗ₜ[R] r)) = r.down • m
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  rfl

private lemma termIso_unit : termIso.hom.hom unitTerm = oneM :=
  (termIso_tmul oneM oneRegular).trans (one_smul R oneM)

private lemma six_smul_zero (m : M) : (op (6 : ℤ) : R) • m = 0 := by
  change cast (op (6 : ℤ)) * m = 0
  rw [cast_six, zero_mul]

private lemma multiplication_smul (x : regular) :
    multiplication.hom x = (op (6 : ℤ) : R) • x := by
  apply ULift.ext
  change x.down * op (6 : ℤ) = op (6 : ℤ) * x.down
  exact mul_comm _ _

private lemma differential_zero : L.d 1 0 = 0 := by
  have hd : L.d 1 0 = F.map multiplication := by
    change F.map (P.complex.d 1 0) = F.map multiplication
    exact congrArg F.map
      (ModuleCat.RegularElement.projectiveResolution_d_one_zero.{0, 0} ℤ 6 six_regular)
  rw [hd]
  apply ModuleCat.hom_ext
  change TensorProduct.map LinearMap.id multiplication.hom = 0
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro x
  change TensorProduct.map LinearMap.id multiplication.hom (m ⊗ₜ[R] x) = 0
  rw [TensorProduct.map_tmul, LinearMap.id_apply, multiplication_smul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', six_smul_zero, TensorProduct.zero_tmul]

private theorem supportTwo (j : ℕ) (hj : 2 ≤ j) : IsZero (P.complex.X j) :=
  ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 0}
    ℤ 6 six_regular j (by omega)

private lemma first_zero : (L.sc 0).f = 0 := by
  change L.d ((ComplexShape.down ℕ).prev 0) 0 = 0
  rw [(ComplexShape.down ℕ).prev_eq' (by rfl)]
  exact differential_zero

private lemma zeroth_outgoing_zero : (L.sc 0).g = 0 := by
  change L.d 0 ((ComplexShape.down ℕ).next 0) = 0
  exact L.shape _ _ (by simp [ComplexShape.down_Rel])

private lemma first_incoming_zero : (L.sc 1).f = 0 := by
  change L.d ((ComplexShape.down ℕ).prev 1) 1 = 0
  rw [(ComplexShape.down ℕ).prev_eq' (by rfl)]
  have hz : IsZero (L.X 2) := F.map_isZero (supportTwo 2 (by decide))
  exact hz.eq_of_src _ _

private lemma first_outgoing_zero : (L.sc 1).g = 0 := by
  change L.d 1 ((ComplexShape.down ℕ).next 1) = 0
  rw [ChainComplex.next_nat_succ 0]
  exact differential_zero

private def zeroHomologyIso (S : ShortComplex C) (hf : S.f = 0) (hg : S.g = 0) :
    S.homology ≅ S.X₂ := (ShortComplex.LeftHomologyData.ofZeros S hf hg).homologyIso

private def cycleClass (S : ShortComplex C) (hg : S.g = 0) (x : S.X₂) : S.homology :=
  S.homologyπ.hom ((S.liftCycles (𝟙 S.X₂) ((Category.id_comp S.g).trans hg)).hom x)

private lemma cycleClass_coordinate (S : ShortComplex C) (hf : S.f = 0) (hg : S.g = 0)
    (x : S.X₂) : (zeroHomologyIso S hf hg).hom.hom (cycleClass S hg x) = x := by
  let h := ShortComplex.LeftHomologyData.ofZeros S hf hg
  have hπ : S.homologyπ ≫ (zeroHomologyIso S hf hg).hom = S.iCycles :=
    h.homologyπ_comp_homologyIso_hom.trans h.cyclesIso_hom_comp_i
  have hc : S.liftCycles (𝟙 S.X₂) ((Category.id_comp S.g).trans hg) ≫
      S.homologyπ ≫ (zeroHomologyIso S hf hg).hom = 𝟙 S.X₂ :=
    (congrArg (fun f => S.liftCycles (𝟙 S.X₂) ((Category.id_comp S.g).trans hg) ≫ f) hπ).trans
      (S.liftCycles_i (𝟙 S.X₂) ((Category.id_comp S.g).trans hg))
  exact congrArg (fun f : S.X₂ ⟶ S.X₂ => f.hom x) hc

private def homologyZeroIso : L.homology 0 ≅ M :=
  zeroHomologyIso (L.sc 0) first_zero zeroth_outgoing_zero ≪≫ termIso
private def homologyOneIso : L.homology 1 ≅ M :=
  zeroHomologyIso (L.sc 1) first_incoming_zero first_outgoing_zero ≪≫ termIso
private abbrev classOne : L.homology 1 := cycleClass (L.sc 1) first_outgoing_zero unitTerm

private lemma classOne_value : homologyOneIso.hom.hom classOne = oneM :=
  (congrArg (fun x : F.obj regular => termIso.hom.hom x)
    (cycleClass_coordinate (L.sc 1) first_incoming_zero first_outgoing_zero unitTerm)).trans
      termIso_unit

private lemma classOne_ne_zero : classOne ≠ 0 := by
  intro h
  have hz := (congrArg (fun x : L.homology 1 => homologyOneIso.hom.hom x) h).trans
    homologyOneIso.hom.hom.map_zero
  exact (by decide : oneM ≠ 0) (classOne_value.symm.trans hz)

private abbrev comparison : ((Tor C 1).obj M).obj N ≅ L.homology 1 := P.isoLeftDerivedObj F 1
private abbrev torOne : ((Tor C 1).obj M).obj N := comparison.inv.hom classOne

private lemma torOne_ne_zero : torOne ≠ 0 := by
  intro h
  have he : comparison.inv.hom classOne = comparison.inv.hom 0 :=
    h.trans comparison.inv.hom.map_zero.symm
  exact classOne_ne_zero (comparison.symm.toLinearEquiv.injective he)

private theorem coefficient_finiteLength : IsFiniteLength R M := by
  let : Finite M := Finite.of_injective (fun x : M => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R M, isArtinian_of_finite (R := R) (M := M)⟩

private theorem tensorTermsTwo (j : ℕ) (hj : j < 2) : IsFiniteLength R (L.X j) := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength

private def dataTwo : FiniteTorData R M N :=
  FiniteTorData.ofResolution R M P 2 supportTwo tensorTermsTwo

private theorem supportThree (j : ℕ) (hj : 3 ≤ j) : IsZero (P.complex.X j) :=
  supportTwo j (by omega)
private theorem tensorTermsThree (j : ℕ) (hj : j < 3) : IsFiniteLength R (L.X j) := by
  by_cases h : j < 2
  · exact tensorTermsTwo j h
  · have he : j = 2 := by omega
    subst j
    have hz : IsZero (L.X 2) := F.map_isZero (supportTwo 2 (by decide))
    have : Subsingleton (L.X 2) := ModuleCat.isZero_iff_subsingleton.mp hz
    exact IsFiniteLength.of_subsingleton

private def dataThree : FiniteTorData R M N :=
  FiniteTorData.ofResolution R M P 3 supportThree tensorTermsThree

private lemma euler_value : torEulerCharacteristic R dataTwo = 0 := by
  have h := FiniteTorData.euler_eq_tensorHomology R M P 2 supportTwo tensorTermsTwo
  change torEulerCharacteristic R dataTwo =
    ∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j * (Module.length R (L.homology j)).toNat at h
  have h₀ : Module.length R (L.homology 0) = Module.length R M :=
    homologyZeroIso.toLinearEquiv.length_eq
  have h₁ : Module.length R (L.homology 1) = Module.length R M :=
    homologyOneIso.toLinearEquiv.length_eq
  exact h.trans (by simp [Finset.sum_range_succ, h₀, h₁])

example : ¬ Module.Flat R M := by
  intro h
  let : Module.Flat R M := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz := six_smul_zero oneM
  have hm : oneM = 0 := Module.Flat.isSMulRegular_of_isRegular (M := M) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneM ≠ 0) hm

example : quotientReduction.hom quotientUnit = oneM := quotient_unit_value
example : quotientUnit ≠ 0 := by
  intro h
  have hz := (congrArg (fun x : N => quotientReduction.hom x) h).trans
    quotientReduction.hom.map_zero
  exact (by decide : oneM ≠ 0) (quotient_unit_value.symm.trans hz)

example : homologyOneIso.hom.hom classOne = oneM := classOne_value
example : classOne ≠ 0 := classOne_ne_zero
example : torOne ≠ 0 := torOne_ne_zero
example : torEulerCharacteristic R dataTwo = 0 := euler_value
example : torEulerCharacteristic R dataTwo = torEulerCharacteristic R dataThree :=
  torEulerCharacteristic_eq_of_data R dataTwo dataThree
example : torEulerCharacteristic R dataThree = 0 :=
  (torEulerCharacteristic_eq_of_data R dataThree dataTwo).trans euler_value

end FiniteEulerTorsionTests
