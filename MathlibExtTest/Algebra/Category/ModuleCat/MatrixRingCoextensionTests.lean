/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.CoextensionLinearCoyoneda
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Coextension over the integer matrix ring

Let `A = M₂(ℤ)` and coextend its regular left module along the identity of `A`.
The linear map `X ↦ X E₂₁` defines a coextension element before applying the
base-linear comparison. Action by `E₁₂` and coefficient postcomposition by
`X ↦ X E₁₂` have different values at one: `E₁₁` and `E₂₂` respectively.
Entry readers distinguish these nonzero values and scalar two from scalar one.
The repeated right-multiplication map by `E₁₂` also gives an exact short complex;
integer restriction preserves its exactness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ModuleCat.CoextensionLinearCoyoneda
open scoped ModuleCat.Algebra

namespace MatrixRingCoextensionTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M : ModuleCat.{0} A := ModuleCat.of A A
private abbrev f : A →ₐ[ℤ] A := AlgHom.id ℤ A
private abbrev F : ModuleCat.{0} A ⥤ ModuleCat.{0} A :=
  ModuleCat.coextendScalars f.toRingHom
private abbrev u : A := Matrix.single 0 1 1
private abbrev v : A := Matrix.single 1 0 1
private abbrev e₀₀ : A := Matrix.single 0 0 1
private abbrev e₁₁ : A := Matrix.single 1 1 1

private lemma uv : u * v = e₀₀ := by
  simp [u, v, e₀₀, Matrix.single_mul_single_same]

private lemma vu : v * u = e₁₁ := by
  simp [u, v, e₁₁, Matrix.single_mul_single_same]

private lemma u_squared : u * u = 0 := by
  simp [u, Matrix.single_mul_single_of_ne]

private lemma uv_vu : u * v + v * u = 1 := by
  rw [uv, vu]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e₀₀, e₁₁, Matrix.single, Matrix.one_apply]

/-- The two off-diagonal integer matrix units do not commute. -/
theorem matrix_factors_do_not_commute : u * v ≠ v * u := by
  intro h
  have h₀ := congrArg (fun x : A => x 0 0) h
  rw [uv, vu] at h₀
  norm_num [e₀₀, e₁₁, Matrix.single] at h₀

private def rightMul (a : A) : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x => x * a
    map_add' := fun x y => add_mul x y a
    map_smul' := fun r x => by
      change (r * x) * a = r * (x * a)
      exact mul_assoc r x a }

private def seed : restrictedRegular ℤ A A f ⟶ M := ModuleCat.ofHom
  { toFun := fun x => x * v
    map_add' := fun x y => add_mul x y v
    map_smul' := fun r x => by
      rw [ModuleCat.restrictScalars.smul_def]
      change (r * x) * v = r * (x * v)
      exact mul_assoc r x v }

private def input : F.obj M := (ModuleCat.CoextendScalars.equiv f.toRingHom M).symm seed.hom
private def baseInput : (coextensionToBase ℤ A A f).obj M := input

private lemma input_apply (x : A) : input x = x * v := rfl

private lemma action_apply : (u • input : F.obj M) (1 : A) = e₀₀ := by
  rw [ModuleCat.CoextendScalars.smul_apply, input_apply, one_mul, uv]

private lemma coefficient_apply : (F.map (rightMul u) input) (1 : A) = e₁₁ := by
  rw [ModuleCat.CoextendScalars.map_apply, input_apply]
  change ((1 : A) * v) * u = e₁₁
  rw [one_mul, vu]

/-- The linear comparison preserves the nonidentity map `X ↦ X E₂₁`. -/
theorem comparison_preserves_seed : coextensionBaseEquiv ℤ A A f M input = seed := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The same coefficient map is postcomposition under the natural comparison. -/
theorem coefficient_comparison :
    coextensionBaseEquiv ℤ A A f M (F.map (rightMul u) input) =
      coextensionBaseEquiv ℤ A A f M input ≫ rightMul u := by
  have h := ConcreteCategory.congr_hom
    ((coextensionBaseIso ℤ A A f).hom.naturality (rightMul u)) input
  change coextensionBaseEquiv ℤ A A f M (F.map (rightMul u) input) =
    coextensionBaseEquiv ℤ A A f M input ≫ rightMul u at h
  exact h

/-- Matrix action and coefficient postcomposition have distinct nonzero readouts at one. -/
theorem action_and_coefficient_readouts :
    coextensionBaseEquiv ℤ A A f M (u • input : F.obj M) (1 : A) = e₀₀ ∧
      coextensionBaseEquiv ℤ A A f M (F.map (rightMul u) input) (1 : A) = e₁₁ := by
  constructor
  · simpa only [coextensionBaseEquiv_apply] using action_apply
  · simpa only [coextensionBaseEquiv_apply] using coefficient_apply

theorem action_differs_from_coefficient_map : F.map (rightMul u) input ≠ (u • input : F.obj M) := by
  intro h
  have h₀ := congrArg (fun g : F.obj M => g (1 : A) 0 0) h
  rw [coefficient_apply, action_apply] at h₀
  norm_num [e₀₀, e₁₁, Matrix.single] at h₀

/-- Base scalar two has entry two on the same coextension element after comparison. -/
theorem base_scalar_two_readout :
    coextensionBaseEquiv ℤ A A f M ((2 : ℤ) • baseInput) (1 : A) 1 0 = 2 := by
  rw [coextensionBaseEquiv_apply, ModuleCat.restrictScalars.smul_def]
  change (((algebraMap ℤ A (2 : ℤ)) • input : F.obj M) (1 : A)) 1 0 = 2
  rw [ModuleCat.CoextendScalars.smul_apply, input_apply, one_mul]
  norm_num [v, Matrix.mul_single_apply_same, Matrix.algebraMap_matrix_apply]

theorem base_scalar_two_changes_comparison :
    coextensionBaseEquiv ℤ A A f M ((2 : ℤ) • baseInput) ≠
      coextensionBaseEquiv ℤ A A f M baseInput := by
  intro h
  have h₀ := congrArg (fun q : restrictedRegular ℤ A A f ⟶ M => q (1 : A) 1 0) h
  rw [base_scalar_two_readout] at h₀
  have hb : coextensionBaseEquiv ℤ A A f M baseInput (1 : A) 1 0 = 1 := by
    change (((1 : A) * v) 1 0) = 1
    norm_num [v, Matrix.single]
  rw [hb] at h₀
  norm_num at h₀

private lemma rightMul_squared : rightMul u ≫ rightMul u = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * u) * u = 0
  rw [mul_assoc, u_squared, mul_zero]

private def sequence : ShortComplex (ModuleCat.{0} A) :=
  ShortComplex.mk (rightMul u) (rightMul u) rightMul_squared

private lemma sequence_exact : sequence.Exact := by
  apply (ShortComplex.moduleCat_exact_iff sequence).2
  intro x hx
  change x * u = 0 at hx
  refine ⟨x * v, ?_⟩
  change (x * v) * u = x
  have hz : x * (u * v) = 0 := by rw [← mul_assoc, hx, zero_mul]
  calc
    (x * v) * u = x * (v * u) := mul_assoc x v u
    _ = x * (u * v) + x * (v * u) := by rw [hz, zero_add]
    _ = x * (u * v + v * u) := (mul_add x (u * v) (v * u)).symm
    _ = x := by rw [uv_vu, mul_one]

/-- Integer restriction preserves this exact, nonzero matrix-multiplication diagram. -/
theorem integer_restriction_exact :
    (sequence.map (ModuleCat.restrictScalars (algebraMap ℤ A))).Exact :=
  ModuleCat.restrictScalars_map_exact (algebraMap ℤ A) sequence sequence_exact

theorem coefficient_map_nonzero : rightMul u ≠ 0 := by
  intro h
  have hx := ConcreteCategory.congr_hom h (v : M)
  change v * u = 0 at hx
  rw [vu] at hx
  have h₁ := congrArg (fun x : A => x 1 1) hx
  norm_num [e₁₁, Matrix.single] at h₁

end MatrixRingCoextensionTests
