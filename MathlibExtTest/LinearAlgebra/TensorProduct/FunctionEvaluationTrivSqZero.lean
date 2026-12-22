/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import all MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationTrivSqZero

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationTrivSqZeroTest

private abbrev S : Subalgebra ℤ (Bool → ℤ) := ⊤
private abbrev M := ZMod 7

private instance : Module ℤᵐᵒᵖ M :=
  Module.compHom M (RingEquiv.toOpposite (R := ℤ)).symm.toRingHom

private instance : IsCentralScalar ℤ M := ⟨fun _ _ ↦ rfl⟩

private abbrev W := TrivSqZeroExt ℤ M

private def leftFn : S := ⟨fun x ↦ if x then 0 else 2, trivial⟩
private def rightFn : S := ⟨fun x ↦ if x then 3 else 0, trivial⟩

private def leftCoeff : W := (3, 2)
private def rightCoeff : W := (5, 4)

private def sectionTensor : S ⊗[ℤ] W :=
  leftFn ⊗ₜ[ℤ] leftCoeff + rightFn ⊗ₜ[ℤ] rightCoeff

private def moduleEval : S ⊗[ℤ] M →ₗ[ℤ] Bool → M :=
  (TensorProduct.piScalarRightHom ℤ ℤ M Bool).comp
    ((S.val.toLinearMap.lTensor M).comp (TensorProduct.comm ℤ S M).toLinearMap)

private theorem moduleEval_tmul (f : S) (m : M) (x : Bool) :
    moduleEval (f ⊗ₜ[ℤ] m) x = f.val x • m := by
  change TensorProduct.piScalarRightHom ℤ ℤ M Bool
    (S.val.toLinearMap.lTensor M (TensorProduct.comm ℤ S M (f ⊗ₜ[ℤ] m))) x = _
  rw [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.piScalarRightHom_tmul]
  rfl

-- The original evaluator reads the two pairs directly on the sum of pure tensors.
example : S.tensorEvalPi W sectionTensor false = ((6, 4) : W) ∧
    S.tensorEvalPi W sectionTensor true = ((15, 5) : W) := by
  have h (x : Bool) : S.tensorEvalPi W sectionTensor x =
      leftFn.val x • leftCoeff + rightFn.val x • rightCoeff := by
    rw [Subalgebra.tensorEvalPi_apply, sectionTensor, map_add,
      Subalgebra.tensorEval_tmul, Subalgebra.tensorEval_tmul]
  constructor <;> rw [h] <;> apply TrivSqZeroExt.ext <;> decide

private theorem nativeSplit_tmul (f : S) (w : W) :
    S.trivSqZeroTensorSplit M (f ⊗ₜ[ℤ] w) = (w.fst • f, f ⊗ₜ[ℤ] w.snd) := by
  have hprod := TensorProduct.prodRight_tmul ℤ ℤ S ℤ M f (w.fst, w.snd)
  have hrid := TensorProduct.rid_tmul f w.fst
  simp only [Subalgebra.trivSqZeroTensorSplit, LinearEquiv.trans_apply, LinearEquiv.refl_apply,
    LinearEquiv.prodCongr_apply]
  exact (congrArg (fun p : (S ⊗[ℤ] ℤ) × (S ⊗[ℤ] M) ↦
    (TensorProduct.rid ℤ S p.1, p.2)) hprod).trans (Prod.ext hrid rfl)

-- In the split tensor the scalar and module comparisons give the same numbers independently.
example :
    let z := S.trivSqZeroTensorSplit M sectionTensor
    z.1.val false = 6 ∧ moduleEval z.2 false = 4 ∧
      z.1.val true = 15 ∧ moduleEval z.2 true = 5 := by
  have hs : S.trivSqZeroTensorSplit M sectionTensor =
      ((3 : ℤ) • leftFn + (5 : ℤ) • rightFn,
        leftFn ⊗ₜ[ℤ] (2 : M) + rightFn ⊗ₜ[ℤ] (4 : M)) := by
    rw [sectionTensor, map_add, nativeSplit_tmul, nativeSplit_tmul]
    rfl
  have hm (x : Bool) : moduleEval (leftFn ⊗ₜ[ℤ] (2 : M) + rightFn ⊗ₜ[ℤ] (4 : M)) x =
      leftFn.val x • (2 : M) + rightFn.val x • (4 : M) := by
    rw [map_add, Pi.add_apply, moduleEval_tmul, moduleEval_tmul]
  dsimp only
  rw [hs]
  exact ⟨by decide, (hm false).trans (by decide), by decide, (hm true).trans (by decide)⟩

private def nilpotentTensor : S ⊗[ℤ] W := leftFn ⊗ₜ TrivSqZeroExt.inr (1 : M)

example : nilpotentTensor * nilpotentTensor = 0 := by
  rw [nilpotentTensor, Algebra.TensorProduct.tmul_mul_tmul, TrivSqZeroExt.inr_mul_inr,
    TensorProduct.tmul_zero]

example : (S.tensorEvalPi W nilpotentTensor false).snd = 2 ∧
    moduleEval (S.trivSqZeroTensorSplit M nilpotentTensor).2 false = 2 := by
  constructor
  · rw [nilpotentTensor, Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul,
      TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr]
    decide
  · simp only [nilpotentTensor, nativeSplit_tmul, TrivSqZeroExt.snd_inr, moduleEval_tmul]
    decide

example : S.tensorEvalPi W nilpotentTensor false ≠ 0 := by
  intro h
  have hz := congrArg TrivSqZeroExt.snd h
  rw [nilpotentTensor, Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul,
    TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at hz
  exact (by decide : leftFn.val false • (1 : M) ≠ 0) hz

-- The pure-tensor and evaluation laws also apply directly to the nilpotent tensor.
example : S.trivSqZeroTensorSplit M nilpotentTensor = (0, leftFn ⊗ₜ[ℤ] (1 : M)) := by
  rw [nilpotentTensor, Subalgebra.trivSqZeroTensorSplit_tmul,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul]

example : S.tensorEvalPi W nilpotentTensor false =
    (((S.trivSqZeroTensorSplit M nilpotentTensor).1).val false,
      moduleEval (S.trivSqZeroTensorSplit M nilpotentTensor).2 false) :=
  S.tensorEvalPi_trivSqZero M nilpotentTensor false

private abbrev Constants : Subalgebra ℤ (Bool → ℤ) := ⊥

private def varyingBody (x : Bool) : W := ((if x then 1 else 2), 0)

-- A zero infinitesimal part cannot compensate for a scalar function outside the subalgebra.
example : varyingBody ∉ Set.range (Constants.tensorEvalPi W) := by
  intro h
  obtain ⟨hb, _⟩ := (Constants.mem_range_tensorEvalPi_trivSqZero_iff M varyingBody).mp h
  obtain ⟨r, hr⟩ := (Algebra.mem_bot (R := ℤ)).mp hb
  have hfalse : r = 2 := congrFun hr false
  have htrue : r = 1 := congrFun hr true
  omega

end FunctionEvaluationTrivSqZeroTest
