/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerTerms
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite-length Euler terms with a nonzero torsion differential

Tensor the native integer multiplication-by-two presentation with ZMod 6ᵐᵒᵖ. Its unit tensor
maps to the tensor represented by two, which a native unitor detects as nonzero. The incoming
boundary in degree zero is genuinely nonzero, so the partial Euler difference is positive.
The full finite Tor Euler characteristic is nevertheless zero because the two resolution
terms have the same finite length. The coefficient map three is also detected as nonzero.

The coefficient is nonflat. The bounded resolution and finite-length tensor terms are proved
from the actual model; no Tor result, homology length or desired isomorphism is assumed.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteEulerNonzeroDifferentialTests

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
  ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 2
private abbrev N : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private theorem two_regular : IsLeftRegular (2 : ℤ) :=
  (IsRegular.of_ne_zero (by decide : (2 : ℤ) ≠ 0)).left
private abbrev P : ProjectiveResolution N :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 two_regular
private abbrev F : C ⥤ C := (tensoringLeft C).obj M
private abbrev L : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev oneM : M := op (1 : ZMod 6)
private abbrev twoM : M := op (2 : ZMod 6)
private abbrev oneRegular : regular := ULift.up (op (1 : ℤ))
private abbrev unitTerm : F.obj regular := oneM ⊗ₜ[R] oneRegular

private def regularIso : regular ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def termIso : F.obj regular ≅ M :=
  F.mapIso regularIso ≪≫ (TensorProduct.rid R A).toModuleIso

private lemma termIso_tmul (m : M) (r : regular) :
    termIso.hom.hom (m ⊗ₜ[R] r) = r.down • m := by
  change TensorProduct.rid R A
    (TensorProduct.map LinearMap.id
      (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (m ⊗ₜ[R] r)) = r.down • m
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  rfl

private lemma differential_unit : (L.d 1 0).hom unitTerm = twoM ⊗ₜ[R] oneRegular := by
  have hd : L.d 1 0 = F.map multiplication := by
    change F.map (P.complex.d 1 0) = F.map multiplication
    exact congrArg F.map
      (ModuleCat.RegularElement.projectiveResolution_d_one_zero.{0, 0} ℤ 2 two_regular)
  rw [hd]
  change TensorProduct.map LinearMap.id multiplication.hom
    (oneM ⊗ₜ[R] oneRegular) = twoM ⊗ₜ[R] oneRegular
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  have hm : multiplication.hom oneRegular = (op (2 : ℤ) : R) • oneRegular := by
    apply ULift.ext
    change op (1 : ℤ) * op (2 : ℤ) = op (2 : ℤ) * op (1 : ℤ)
    exact mul_comm _ _
  rw [hm, TensorProduct.tmul_smul]
  rfl

private lemma differential_value : termIso.hom.hom ((L.d 1 0).hom unitTerm) = twoM :=
  (congrArg (fun x : F.obj regular => termIso.hom.hom x) differential_unit).trans
    ((termIso_tmul twoM oneRegular).trans (one_smul R twoM))

private lemma differential_ne_zero : L.d 1 0 ≠ 0 := by
  intro h
  have hz := congrArg (fun f : L.X 1 ⟶ L.X 0 => termIso.hom.hom (f.hom unitTerm)) h
  have hzero : termIso.hom.hom ((0 : L.X 1 ⟶ L.X 0).hom unitTerm) = 0 := by
    exact termIso.hom.hom.map_zero
  exact (by decide : twoM ≠ 0) (differential_value.symm.trans (hz.trans hzero))

private abbrev B : C := Abelian.image (C := C) (L.d 1 0)
private abbrev boundaryUnit : B := (Abelian.factorThruImage (L.d 1 0)).hom unitTerm

private lemma boundaryUnit_value :
    termIso.hom.hom ((Abelian.image.ι (L.d 1 0)).hom boundaryUnit) = twoM := by
  have h := congrArg (fun f : L.X 1 ⟶ L.X 0 => termIso.hom.hom (f.hom unitTerm))
    (Abelian.image.fac (L.d 1 0))
  exact h.trans differential_value

private lemma boundaryUnit_ne_zero : boundaryUnit ≠ 0 := by
  intro h
  have hz := congrArg (fun x : B =>
    termIso.hom.hom ((Abelian.image.ι (L.d 1 0)).hom x)) h
  have hzero : termIso.hom.hom ((Abelian.image.ι (L.d 1 0)).hom (0 : B)) = 0 :=
    (congrArg termIso.hom.hom ((Abelian.image.ι (L.d 1 0)).hom.map_zero)).trans
      termIso.hom.hom.map_zero
  exact (by decide : twoM ≠ 0) (boundaryUnit_value.symm.trans (hz.trans hzero))

private theorem coefficient_finiteLength : IsFiniteLength R M := by
  let : Finite M :=
    Finite.of_injective (fun x : M => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R M, isArtinian_of_finite (R := R) (M := M)⟩
private theorem supportTwo (j : ℕ) (hj : 2 ≤ j) : IsZero (P.complex.X j) :=
  ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 0}
    ℤ 2 two_regular j (by omega)
private theorem tensorTermsTwo (j : ℕ) (hj : j < 2) : IsFiniteLength R (L.X j) := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength
private def dataTwo : FiniteTorData R M N :=
  FiniteTorData.ofResolution R M P 2 supportTwo tensorTermsTwo

private lemma partial_euler_positive :
    0 < ((Module.length R (L.X 0)).toNat : ℤ) -
      (Module.length R (L.homology 0)).toNat := by
  have hb : IsFiniteLength R B :=
    (tensorTermsTwo 0 (by decide)).of_injective (f := (Abelian.image.ι (L.d 1 0)).hom)
      ((ModuleCat.mono_iff_injective (Abelian.image.ι (L.d 1 0))).mp inferInstance)
  have : Nontrivial B := nontrivial_of_ne boundaryUnit 0 boundaryUnit_ne_zero
  have hn : 0 < (Module.length R B).toNat :=
    ENat.toNat_pos (Module.length_pos.ne') (Module.length_ne_top_iff.mpr hb)
  have hp : 0 < ((Module.length R B).toNat : ℤ) := by exact_mod_cast hn
  have he := ChainComplex.finiteLengthEuler_boundary L 0
    (fun i hi => tensorTermsTwo i (Nat.lt_of_le_of_lt hi (by decide : 0 < 2)))
  have hcalc : ((Module.length R (L.X 0)).toNat : ℤ) -
      (Module.length R (L.homology 0)).toNat = (Module.length R B).toNat := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      one_mul, zero_add] using! he
  rw [hcalc]
  exact hp

private lemma euler_value : torEulerCharacteristic R dataTwo = 0 := by
  have h := FiniteTorData.euler_eq_tensorTerms R M P 2 supportTwo tensorTermsTwo
  change torEulerCharacteristic R dataTwo =
    ∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j * (Module.length R (L.X j)).toNat at h
  have h₀ : Module.length R (L.X 0) = Module.length R M := termIso.toLinearEquiv.length_eq
  have h₁ : Module.length R (L.X 1) = Module.length R M := termIso.toLinearEquiv.length_eq
  have hterms : ((Module.length R (L.X 0)).toNat : ℤ) +
      -((Module.length R (L.X 1)).toNat : ℤ) = 0 := by
    rw [h₀, h₁, add_neg_cancel]
  exact h.trans (by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, one_mul, neg_one_mul] using! hterms)

private abbrev coefficient : M ⟶ M := (op (3 : ℤ) : R) • (𝟙 M)
private abbrev termCoefficient : F.obj regular ⟶ F.obj regular :=
  ((tensoringLeft C).map coefficient).app regular
private lemma coefficient_value : termIso.hom.hom (termCoefficient.hom unitTerm) =
    op (3 : ZMod 6) := by
  change termIso.hom.hom (TensorProduct.map coefficient.hom LinearMap.id
    (oneM ⊗ₜ[R] oneRegular)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, termIso_tmul]
  change (1 : R) • coefficient.hom oneM = _
  rw [one_smul]
  rfl

example : ¬ Module.Flat R M := by
  intro h
  let : Module.Flat R M := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneM = 0 := by decide
  have hm : oneM = 0 := Module.Flat.isSMulRegular_of_isRegular (M := M) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneM ≠ 0) hm

example : termIso.hom.hom ((L.d 1 0).hom unitTerm) = twoM := differential_value
example : L.d 1 0 ≠ 0 := differential_ne_zero
example : boundaryUnit ≠ 0 := boundaryUnit_ne_zero
example : 0 < ((Module.length R (L.X 0)).toNat : ℤ) -
    (Module.length R (L.homology 0)).toNat := partial_euler_positive
example : torEulerCharacteristic R dataTwo = 0 := euler_value
example : termIso.hom.hom (termCoefficient.hom unitTerm) = op (3 : ZMod 6) := coefficient_value
example : termCoefficient ≠ 0 := by
  intro h
  have hz := congrArg (fun f : F.obj regular ⟶ F.obj regular => termIso.hom.hom (f.hom unitTerm)) h
  exact (by decide : op (3 : ZMod 6) ≠ 0)
    (coefficient_value.symm.trans (hz.trans termIso.hom.hom.map_zero))

end FiniteEulerNonzeroDifferentialTests
