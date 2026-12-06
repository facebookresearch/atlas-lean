/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFamilySubstitutionBaseChange
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped DualNumber TensorProduct

noncomputable section

namespace CartesianFamilySubstitutionBaseChangeTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev coord : S := increment (0 : E) 0
local notation "F(" C ")" => S ⊗[ℝ] C

section Families

variable {C D I J : Type*} [CommRing C] [Algebra ℝ C] [CommRing D] [Algebra ℝ D]
  [Finite I] [Finite J]

private def firstTuple (d : C) : Fin 1 → F(C) :=
  fun _ ↦ coord ⊗ₜ[ℝ] (1 : C) + (1 : S) ⊗ₜ[ℝ] d

private def secondTuple (d : C) : Fin 1 → F(C) :=
  fun _ ↦ (coord ^ 2) ⊗ₜ[ℝ] (1 : C) + (1 : S) ⊗ₜ[ℝ] d

variable (basis : Module.Basis I ℝ C) (α : C →ₐ[ℝ] ℝ) (k : ℕ)
  (hk : RingHom.ker α.toRingHom ^ (k + 1) = ⊥)

private def composite (d : C) : F(C) →ₐ[ℝ] F(C) :=
  (evaluateFamilyTensor (b := 1) basis α k hk (firstTuple d)).comp
    (evaluateFamilyTensor basis α k hk (secondTuple d))

private theorem eval_composite (d : C) (x : E) :
    S.tensorEval C x (composite basis α k hk d (coord ⊗ₜ[ℝ] (1 : C))) =
      (algebraMap ℝ C (x 0) + d) ^ 2 + d := by
  have hcoord : coord.val x = x 0 := by change (x - 0) 0 = x 0; rw [sub_zero]
  simp only [composite, AlgHom.comp_apply, evaluateFamilyTensor_tmul,
    ← Algebra.TensorProduct.one_def, mul_one, evaluateFamily_coordinate]
  simp only [secondTuple, map_add, evaluateFamilyTensor_tmul, map_pow, evaluateFamily_coordinate,
    map_one, one_mul, ← Algebra.TensorProduct.one_def, mul_one]
  simp only [firstTuple, map_add, Subalgebra.tensorEval_tmul, hcoord,
    Subalgebra.coe_one, Pi.one_apply, one_smul, ← Algebra.algebraMap_eq_smul_one]

variable (basis' : Module.Basis J ℝ D) (β : D →ₐ[ℝ] ℝ) (l : ℕ)
  (hl : RingHom.ker β.toRingHom ^ (l + 1) = ⊥)
variable (η : C →ₐ[ℝ] D) (d : C)
local notation "M" => Algebra.TensorProduct.map (AlgHom.id ℝ S) η

private theorem map_first_tuple : (fun i ↦ M (firstTuple d i)) = firstTuple (η d) := by
  funext i
  simp [firstTuple]

private theorem map_second_tuple : (fun i ↦ M (secondTuple d i)) = secondTuple (η d) := by
  funext i
  simp [secondTuple]

private theorem compare_composites :
    (M).comp (composite basis α k hk d) = (composite basis' β l hl (η d)).comp M := by
  have h := map_comp_evaluateFamilyTensor_comp basis α k hk basis' β l hl η
    (firstTuple d) (secondTuple d)
  change (M).comp (composite basis α k hk d) = _ at h
  rw [← evaluateFamilyTensor_comp basis' β l hl _ basis' l hl] at h
  simpa only [map_first_tuple η d, map_second_tuple η d, composite] using h

private theorem eval_two_paths (x : E) :
    S.tensorEval D x (M (composite basis α k hk d (coord ⊗ₜ[ℝ] (1 : C)))) =
      (algebraMap ℝ D (x 0) + η d) ^ 2 + η d ∧
    S.tensorEval D x (composite basis' β l hl (η d) (M (coord ⊗ₜ[ℝ] (1 : C)))) =
      (algebraMap ℝ D (x 0) + η d) ^ 2 + η d := by
  constructor
  · have h := AlgHom.congr_fun (S.tensorEval_comp_map_coeff η x)
      (composite basis α k hk d (coord ⊗ₜ[ℝ] (1 : C)))
    simp only [AlgHom.comp_apply] at h
    rw [h, eval_composite, map_add, map_pow, map_add, AlgHom.commutes]
  · simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, eval_composite]

end Families

private abbrev Low := DualNumber ℝ
private abbrev High := DualNumber Low
private abbrev LowIndex := Unit ⊕ Unit
private abbrev HighIndex := LowIndex ⊕ LowIndex
private abbrev lowBasis : Module.Basis LowIndex ℝ Low :=
  DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)
private abbrev highBasis : Module.Basis HighIndex ℝ High := DualNumber.basisAlong lowBasis
private abbrev lowAug := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)
private abbrev highAug := DualNumber.augmentationAlong lowAug
private abbrev lower : High →ₐ[ℝ] Low := TrivSqZeroExt.fstHom ℝ Low Low
private def δ : High := TrivSqZeroExt.inl (ε : Low) + ε

private theorem lowBound : RingHom.ker lowAug.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private theorem highBound : RingHom.ker highAug.toRingHom ^ (2 + 1) = ⊥ :=
  DualNumber.ker_augmentationAlong_pow_succ _ _ lowBound

private theorem δ_lower : lower δ = (ε : Low) := by simp [δ]

private theorem δ_sq_ne_zero : δ ^ 2 ≠ 0 := by
  intro hz
  have h := congrArg (fun z : High ↦ z.snd.snd) hz
  norm_num [δ, pow_two, DualNumber.snd_mul] at h

example : lowAug.comp lower = highAug := by
  apply AlgHom.ext
  intro z
  exact (DualNumber.augmentationAlong_apply lowAug z).symm

example : δ ^ 2 ≠ 0 ∧ lower (δ ^ 2) = 0 ∧ lower δ ≠ 0 := by
  refine ⟨δ_sq_ne_zero, ?_, ?_⟩
  · rw [map_pow, δ_lower, DualNumber.eps_pow_two]
  · rw [δ_lower]
    intro h
    have hs := congrArg TrivSqZeroExt.snd h
    simp at hs

private local instance : Semiring F(High) :=
  Algebra.TensorProduct.instSemiring (R := ℝ) (A := ↥S) (B := High)

private local instance : Algebra ℝ F(High) :=
  Algebra.TensorProduct.instAlgebra (R := ℝ) (A := ↥S) (B := High)

private local instance : Semiring F(Low) :=
  Algebra.TensorProduct.instSemiring (R := ℝ) (A := ↥S) (B := Low)

private local instance : Algebra ℝ F(Low) :=
  Algebra.TensorProduct.instAlgebra (R := ℝ) (A := ↥S) (B := Low)

private def highComposite : F(High) →ₐ[ℝ] F(High) :=
  @composite High HighIndex inferInstance inferInstance inferInstance
    highBasis highAug 2 highBound δ

private def lowComposite : F(Low) →ₐ[ℝ] F(Low) :=
  @composite Low LowIndex inferInstance inferInstance inferInstance lowBasis lowAug 1 lowBound
    (lower δ)

private def coefficientMap : F(High) →ₐ[ℝ] F(Low) :=
  Algebra.TensorProduct.map (AlgHom.id ℝ S) lower

private def input : F(High) := coord ⊗ₜ[ℝ] (1 : High)

example : S.tensorEval High (0 : E) (highComposite input) - δ = δ ^ 2 := by
  have h := @eval_composite High HighIndex inferInstance inferInstance inferInstance
    highBasis highAug 2 highBound δ (0 : E)
  change S.tensorEval High (0 : E) (highComposite input) = _ at h
  rw [h]
  simp

-- The value at zero retains the linear offset on both paths, after losing the quadratic term.
example : S.tensorEval Low (0 : E) (coefficientMap (highComposite input)) = ε ∧
    S.tensorEval Low (0 : E) (lowComposite (coefficientMap input)) = ε := by
  have h := @eval_two_paths High Low HighIndex LowIndex inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance highBasis highAug 2 highBound lowBasis lowAug 1
    lowBound lower δ (0 : E)
  change S.tensorEval Low (0 : E) (coefficientMap (highComposite input)) = _ ∧
    S.tensorEval Low (0 : E) (lowComposite (coefficientMap input)) = _ at h
  simp only [δ_lower, PiLp.zero_apply, map_zero, zero_add, DualNumber.eps_pow_two] at h
  exact h

example : coefficientMap.comp highComposite = lowComposite.comp coefficientMap :=
  @compare_composites High Low HighIndex LowIndex inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance highBasis highAug 2 highBound lowBasis lowAug 1
    lowBound lower δ

end CartesianFamilySubstitutionBaseChangeTest
