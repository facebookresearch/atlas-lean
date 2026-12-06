/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationSumBlocks
import Mathlib.Algebra.DualNumber

/-!
# Evaluation on two proper scalar function blocks

The left scalar algebra only sees the first Boolean coordinate and the right one
only sees the second. A tensor has different scalar and nilpotent values in the
two blocks. A function can pass the left range condition while failing the right.
-/

open scoped DualNumber TensorProduct

noncomputable section

namespace FunctionEvaluationSumBlocksTest

private abbrev P := Bool × Bool
private abbrev B := ℚ[ε]

private def fiberFunctions (p : P → Bool) : Subalgebra ℚ (P → ℚ) where
  carrier := { f | ∀ x y, p x = p y → f x = f y }
  mul_mem' hf hg x y h := by rw [Pi.mul_apply, Pi.mul_apply, hf x y h, hg x y h]
  add_mem' hf hg x y h := by rw [Pi.add_apply, Pi.add_apply, hf x y h, hg x y h]
  algebraMap_mem' _ _ _ _ := rfl

private abbrev S := fiberFunctions (fun x ↦ x.1)
private abbrev T := fiberFunctions (fun x ↦ x.2)

private def indicator (p : P → Bool) (b : Bool) : fiberFunctions p :=
  ⟨fun x ↦ if p x = b then 1 else 0,
    fun _ _ h ↦ congrArg (fun q : Bool ↦ if q = b then (1 : ℚ) else 0) h⟩

private theorem not_le_ST : ¬ S ≤ T := by
  intro h
  have hf : (indicator Prod.fst true).val ∈ T := h (indicator Prod.fst true).property
  exact zero_ne_one (show (0 : ℚ) = 1 from hf (false, false) (true, false) rfl)

private theorem not_le_TS : ¬ T ≤ S := by
  intro h
  have hf : (indicator Prod.snd true).val ∈ S := h (indicator Prod.snd true).property
  exact zero_ne_one (show (0 : ℚ) = 1 from hf (false, false) (false, true) rfl)

example : S ≠ T ∧ S ≠ ⊤ ∧ T ≠ ⊤ :=
  ⟨fun h ↦ not_le_ST h.le, fun h ↦ not_le_TS (h.symm ▸ le_top),
    fun h ↦ not_le_ST (h.symm ▸ le_top)⟩

private def leftTensor : S ⊗[ℚ] B :=
  indicator Prod.fst false ⊗ₜ[ℚ] (2 : B) + indicator Prod.fst true ⊗ₜ[ℚ] (ε : B)

private def rightTensor : T ⊗[ℚ] B :=
  indicator Prod.snd false ⊗ₜ[ℚ] (1 : B) + indicator Prod.snd true ⊗ₜ[ℚ] ((3 : B) + ε)

private def combined : (S.sumBlocks T) ⊗[ℚ] B :=
  (S.sumBlocksTensorEquiv T B).symm (leftTensor, rightTensor)

private theorem combined_readback :
    (S.sumBlocks T).tensorEvalPi B combined =
      Sum.elim (S.tensorEvalPi B leftTensor) (T.tensorEvalPi B rightTensor) := by
  apply (AlgEquiv.sumArrowEquivProdArrow P P ℚ B).injective
  rw [S.tensorEvalPi_sumBlocks_eq_prod T]
  unfold combined
  rw [LinearEquiv.apply_symm_apply]
  rfl

example : ((S.sumBlocks T).tensorEvalPi B combined (.inl (false, true))).fst = 2 ∧
    ((S.sumBlocks T).tensorEvalPi B combined (.inl (true, false))).snd = 1 ∧
    ((S.sumBlocks T).tensorEvalPi B combined (.inr (false, true))).fst = 3 ∧
    ((S.sumBlocks T).tensorEvalPi B combined (.inr (false, true))).snd = 1 := by
  rw [combined_readback]
  have hleft₀ : S.tensorEvalPi B leftTensor (false, true) = (2 : B) := by
    simp [leftTensor, indicator]
  have hleft₁ : S.tensorEvalPi B leftTensor (true, false) = (ε : B) := by
    simp [leftTensor, indicator]
  have hright : T.tensorEvalPi B rightTensor (false, true) = (3 : B) + ε := by
    simp [rightTensor, indicator]
  change (S.tensorEvalPi B leftTensor (false, true)).fst = 2 ∧
    (S.tensorEvalPi B leftTensor (true, false)).snd = 1 ∧
    (T.tensorEvalPi B rightTensor (false, true)).fst = 3 ∧
    (T.tensorEvalPi B rightTensor (false, true)).snd = 1
  rw [hleft₀, hleft₁, hright]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [TrivSqZeroExt.fst_add]
    change (3 : ℚ) + 0 = 3
    exact add_zero _
  · rw [TrivSqZeroExt.snd_add, show (3 : B).snd = 0 from TrivSqZeroExt.snd_natCast 3]
    change (0 : ℚ) + 1 = 1
    exact zero_add _

private def rejectedRight (y : P) : B := if y.1 then 1 else 0

private theorem rejectedRight_notMem : rejectedRight ∉ (T.tensorEvalPi B).range := by
  intro h
  obtain ⟨v, hv⟩ := (AlgHom.mem_range _).mp h
  have same (w : T ⊗[ℚ] B) : T.tensorEvalPi B w (false, false) =
      T.tensorEvalPi B w (true, false) := by
    induction w using TensorProduct.inductionOn with
    | tmul s b =>
      simp only [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
      rw [s.property (false, false) (true, false) rfl]
    | add u v hu hv =>
      simp only [map_add, Pi.add_apply, hu, hv]
  have hs := same v
  rw [hv] at hs
  exact zero_ne_one (show (0 : B) = 1 from hs)

-- Only the right restriction fails the range criterion.
example : (S.tensorEvalPi B leftTensor) ∈ (S.tensorEvalPi B).range ∧
    Sum.elim (S.tensorEvalPi B leftTensor) rejectedRight ∉
      ((S.sumBlocks T).tensorEvalPi B).range := by
  refine ⟨AlgHom.mem_range_self _ _, ?_⟩
  rw [S.tensorEvalPi_sumBlocks_range T B]
  intro h
  exact rejectedRight_notMem h.2

end FunctionEvaluationSumBlocksTest
