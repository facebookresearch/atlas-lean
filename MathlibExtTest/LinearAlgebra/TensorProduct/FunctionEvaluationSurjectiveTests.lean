/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationSurjective
import Mathlib.Algebra.DualNumber

/-!
The two tagged copies of each point have the same tensor evaluation. Removing the tags
recovers the original function, including its nonzero infinitesimal coefficient.
-/

open scoped DualNumber TensorProduct

noncomputable section

namespace FunctionEvaluationSurjectiveTest

private abbrev Y := Bool × Bool
private abbrev X := Y × Bool
private abbrev B := ℚ[ε]
private abbrev forgetTag : X → Y := Prod.fst

private theorem onto : Function.Surjective forgetTag := fun y ↦ ⟨(y, false), rfl⟩

private def S : Subalgebra ℚ (Y → ℚ) where
  carrier := { f | ∀ u v : Y, u.1 = v.1 → f u = f v }
  mul_mem' hf hg u v h := by rw [Pi.mul_apply, Pi.mul_apply, hf u v h, hg u v h]
  add_mem' hf hg u v h := by rw [Pi.add_apply, Pi.add_apply, hf u v h, hg u v h]
  algebraMap_mem' _ _ _ _ := rfl

private def indicator (b : Bool) : S :=
  ⟨fun y ↦ if y.1 = b then 1 else 0,
    fun _ _ h ↦ congrArg (fun a : Bool ↦ if a = b then (1 : ℚ) else 0) h⟩

private def tensor : S ⊗[ℚ] B :=
  indicator false ⊗ₜ[ℚ] (2 : B) + indicator true ⊗ₜ[ℚ] (ε : B)

private abbrev pulled := S.pointPullback forgetTag
private abbrev transfer : S ⊗[ℚ] B ≃ₐ[ℚ] pulled ⊗[ℚ] B :=
  Algebra.TensorProduct.congr (S.pointPullbackEquiv forgetTag onto) AlgEquiv.refl

private def output (x : X) : B := if x.1.1 then ε else 2
private def descent (y : Y) : B := if y.1 then ε else 2

private theorem eval_tensor : S.tensorEvalPi B tensor = descent := by
  funext y
  rcases y with ⟨a, b⟩
  cases a <;> simp [tensor, descent, indicator]

private theorem eval_transfer : pulled.tensorEvalPi B (transfer tensor) = output := by
  funext x
  rcases x with ⟨⟨a, b⟩, tag⟩
  cases a <;> simp [tensor, Algebra.TensorProduct.congr_apply, output, indicator]

example : pulled.tensorEvalPi B (transfer tensor) = S.tensorEvalPi B tensor ∘ forgetTag :=
  S.tensorEvalPi_pointPullback forgetTag onto tensor

example : ((true, false), false) ≠ (((true, false), true) : X) := by decide

example : pulled.tensorEvalPi B (transfer tensor) ((false, true), true) = (2 : B) := by
  rw [eval_transfer]
  rfl

example : (pulled.tensorEvalPi B (transfer tensor) ((true, false), false)).snd = 1 ∧
    (pulled.tensorEvalPi B (transfer tensor) ((true, false), true)).snd = 1 := by
  rw [eval_transfer]
  exact ⟨rfl, rfl⟩

example : ∃! v : Y → B, v ∈ (S.tensorEvalPi B).range ∧ v ∘ forgetTag = output := by
  refine ⟨descent, ⟨⟨tensor, eval_tensor⟩, rfl⟩, ?_⟩
  intro v hv
  exact onto.injective_comp_right hv.2

example : output ∈ (pulled.tensorEvalPi B).range := by
  apply (S.mem_tensorEvalPi_pointPullback_range_iff forgetTag onto output).2
  refine ⟨fun _ _ h ↦ congrArg descent h, ⟨tensor, ?_⟩⟩
  change S.tensorEvalPi B tensor = output ∘ Function.surjInv onto
  rw [eval_tensor]
  funext y
  exact congrArg descent (Function.surjInv_eq onto y).symm

/-- An output that depends on the tag cannot be in the pulled-back evaluation range. -/
example : (fun x : X ↦ if x.2 then (1 : B) else 0) ∉ (pulled.tensorEvalPi B).range := by
  intro h
  have hf := ((S.mem_tensorEvalPi_pointPullback_range_iff forgetTag onto _).1 h).1
    ((false, false), false) ((false, false), true) rfl
  exact zero_ne_one (show (0 : B) = 1 from hf)

private def badDescent (y : Y) : B := if y.2 then 1 else 0

private theorem badDescent_notMem : badDescent ∉ (S.tensorEvalPi B).range := by
  rintro ⟨z, hz⟩
  have same (w : S ⊗[ℚ] B) :
      S.tensorEvalPi B w (false, false) = S.tensorEvalPi B w (false, true) := by
    induction w using TensorProduct.inductionOn with
    | tmul s b =>
      simp only [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
      rw [s.property (false, false) (false, true) rfl]
    | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  change S.tensorEvalPi B z = badDescent at hz
  have h := same z
  rw [hz] at h
  exact zero_ne_one (show (0 : B) = 1 from h)

/-- Fiber constancy is not enough: the descended function must respect the scalar algebra. -/
example : (badDescent ∘ forgetTag) ∉ (pulled.tensorEvalPi B).range := by
  intro h
  have hd := ((S.mem_tensorEvalPi_pointPullback_range_iff forgetTag onto _).1 h).2
  have he : (badDescent ∘ forgetTag) ∘ Function.surjInv onto = badDescent := by
    funext y
    exact congrArg badDescent (Function.surjInv_eq onto y)
  exact badDescent_notMem (he ▸ hd)

end FunctionEvaluationSurjectiveTest
