/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationPointPartition
import Mathlib.Algebra.DualNumber

/-!
The two fibers of the first projection on `Bool × Bool` have two points each.
Reconstruction gives `ε` on the first fiber and `1 + ε` on the other. A section
which takes different values at two points of one fiber is excluded.
-/

noncomputable section

open scoped DualNumber TensorProduct

namespace FunctionEvaluationPointPartitionTest

private abbrev X := Bool × Bool
private abbrev A : Subalgebra ℚ (Bool → ℚ) := ⊤
private abbrev S : Subalgebra ℚ (X → ℚ) := A.pointPullback Prod.fst
private abbrev B := ℚ[ε]

private theorem fst_surj : Function.Surjective (Prod.fst : X → Bool) :=
  fun b ↦ ⟨(b, false), rfl⟩

private def scalarMark : A := ⟨fun b ↦ if b then 1 else 0, trivial⟩

private theorem partition_iff (x y : X) : (S.evaluationSetoid).r x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    have he := h (A.pointPullbackEquiv Prod.fst fst_surj scalarMark)
    simp only [Subalgebra.pointPullbackEquiv_apply, scalarMark] at he
    rcases x with ⟨left, x⟩
    rcases y with ⟨right, y⟩
    cases left <;> cases right <;> simp_all
  · intro h f
    obtain ⟨g, rfl⟩ := (A.pointPullbackEquiv Prod.fst fst_surj).surjective f
    simp only [Subalgebra.pointPullbackEquiv_apply, h]

private def intended (x : X) : B := if x.1 then 1 + ε else ε

private def prescribed : Quotient S.evaluationSetoid → B :=
  Quotient.lift intended fun x y h ↦ by simp [intended, (partition_iff x y).1 h]

private def reconstructed : S ⊗[ℚ] B :=
  (S.tensorEvaluationPartitionEquiv B).symm prescribed

private def indicator (label : Bool) : S :=
  (A.pointPullbackEquiv Prod.fst fst_surj) ⟨fun b ↦ if b = label then 1 else 0, trivial⟩

private def assembled : S ⊗[ℚ] B :=
  indicator false ⊗ₜ[ℚ] ε + indicator true ⊗ₜ[ℚ] (1 + ε)

private theorem assembled_read (x : X) : S.tensorEvalPi B assembled x = intended x := by
  rcases x with ⟨label, point⟩
  cases label <;> simp [assembled, intended, indicator, Subalgebra.pointPullbackEquiv_apply]

private theorem comparison_indicator_tmul (label : Bool) (b : B) (x : X) :
    S.tensorEvaluationPartitionEquiv B (indicator label ⊗ₜ[ℚ] b)
      (Quotient.mk S.evaluationSetoid x) = (if x.1 = label then (1 : ℚ) else 0) • b := by
  have h := S.evaluationPartitionEquiv_apply (S.evaluationPartitionEquiv.symm (indicator label)) x
  rw [AlgEquiv.apply_symm_apply] at h
  have hs : S.evaluationPartitionEquiv.symm (indicator label) (Quotient.mk S.evaluationSetoid x) =
      if x.1 = label then (1 : ℚ) else 0 := by
    rw [← h]
    exact A.pointPullbackEquiv_apply Prod.fst fst_surj _ x
  classical
  simp [Subalgebra.tensorEvaluationPartitionEquiv, Algebra.TensorProduct.congr_apply, hs]

private theorem reconstruction_eq_assembled : reconstructed = assembled := by
  apply (S.tensorEvaluationPartitionEquiv B).injective
  rw [reconstructed, AlgEquiv.apply_symm_apply]
  funext c
  induction c using Quotient.inductionOn with
  | _ x =>
    change intended x = (S.tensorEvaluationPartitionEquiv B) assembled
      (Quotient.mk S.evaluationSetoid x)
    rcases x with ⟨block, point⟩
    cases block <;> simp [assembled, intended, comparison_indicator_tmul]

example : S.tensorEvalPi B reconstructed (false, false) = ε :=
  reconstruction_eq_assembled.symm ▸ assembled_read (false, false)

example : S.tensorEvalPi B reconstructed (false, true) = ε :=
  reconstruction_eq_assembled.symm ▸ assembled_read (false, true)

example : S.tensorEvalPi B reconstructed (true, false) = 1 + ε :=
  reconstruction_eq_assembled.symm ▸ assembled_read (true, false)

example : S.tensorEvalPi B reconstructed (true, true) = 1 + ε :=
  reconstruction_eq_assembled.symm ▸ assembled_read (true, true)

example (a : Quotient S.evaluationSetoid → B) :
    S.tensorEvalPi B ((S.tensorEvaluationPartitionEquiv B).symm a) (true, true) =
      a (Quotient.mk S.evaluationSetoid (true, true)) :=
  S.tensorEvalPi_partition_symm B a _

private def badValue (x : X) : B := if x.2 then ε else 0

example : badValue ∉ (S.tensorEvalPi B).range := by
  intro h
  obtain ⟨z, hz⟩ := (AlgHom.mem_range _).1 h
  have hxy : (S.evaluationSetoid).r (false, false) (false, true) := (partition_iff _ _).2 rfl
  have he (w : S ⊗[ℚ] B) : S.tensorEvalPi B w (false, false) =
      S.tensorEvalPi B w (false, true) := by
    induction w using TensorProduct.inductionOn with
    | tmul f b => simp only [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul, hxy f]
    | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  have ho := he z
  rw [hz] at ho
  have hn := congrArg TrivSqZeroExt.snd ho
  simp [badValue] at hn

end FunctionEvaluationPointPartitionTest
