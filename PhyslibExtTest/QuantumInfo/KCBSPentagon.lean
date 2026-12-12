/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.KCBSPentagon
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix HermitianMat KCBS
open scoped Matrix Kronecker ComplexOrder

namespace KCBSPentagonExamples

-- The bound needs no finite-dimensional hypothesis even when stated for actual operators
-- and vector-state Born expectations on a complex Hilbert space.
private def vectorState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (E →L[ℂ] E) →ₗ[ℝ] ℝ where
  toFun T := (inner ℂ x (T x)).re
  map_add' A B := by simp
  map_smul' r T := by simp

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (x : E) (hx : ‖x‖ = 1) (P : Fin 5 → E →L[ℂ] E) (hp : ∀ i, IsStarProjection (P i))
    (hn : ∀ i, P i * P (i+1) = 0) : ∑ i, (inner ℂ x (P i x)).re ≤ Real.sqrt 5 := by
  apply projector_bound (vectorState x) _ _ P hp hn
  · change (inner ℂ x x).re = 1; simp [inner_self_eq_norm_sq_to_K, hx]
  · intro T
    change 0 ≤ (inner ℂ x ((ContinuousLinearMap.adjoint T) (T x))).re
    rw [ContinuousLinearMap.adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K]
    exact_mod_cast (sq_nonneg ‖T x‖)

private abbrev Q := Fin 3
private abbrev A := Fin 2
private def axis := MState.pure (Ket.basis (0 : Q))
private def ray (i : Fin 5) := MState.pure (qutritRay i)
private def doubled (i : Fin 5) : HermitianMat (Q × A) ℂ := (ray i).M.kronecker 1

-- Tensoring with a maximally mixed ancillary qubit keeps the violation: the five yes effects
-- are now trace-two projections on dimension six, still orthogonal to their neighbors.
example :
    (∀ i, (doubled i).mat * (doubled i).mat = (doubled i).mat ∧ (doubled i).trace = 2) ∧
    (∀ i, (doubled i).mat * (doubled (i+1)).mat = 0) ∧
    2 < ∑ i, (axis.prod (MState.uniform : MState A)).exp_val (doubled i) := by
  have prob (i : Fin 5) : (axis.prod (MState.uniform : MState A)).exp_val (doubled i) =
      axis.exp_val (ray i).M := by
    unfold MState.exp_val
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    change (((axis.m ⊗ₖ (MState.uniform : MState A).m) *
      ((ray i).m ⊗ₖ (1 : Matrix A A ℂ))).trace).re = _
    rw [← Matrix.mul_kronecker_mul, mul_one, Matrix.trace_kronecker, MState.tr', mul_one]; rfl
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_, ?_⟩
  · change ((ray i).m ⊗ₖ (1 : Matrix A A ℂ)) * _ = _
    rw [show (doubled i).mat = (ray i).m ⊗ₖ (1 : Matrix A A ℂ) from rfl,
      ← Matrix.mul_kronecker_mul, mul_one,
      show (ray i).m * (ray i).m = (ray i).m from MState.pure_mul_self _]
  · simp [doubled, HermitianMat.trace_kronecker, HermitianMat.trace_one]
  · change ((ray i).m ⊗ₖ (1 : Matrix A A ℂ)) * ((ray (i+1)).m ⊗ₖ (1 : Matrix A A ℂ)) = 0
    rw [← Matrix.mul_kronecker_mul, show (ray i).m * (ray (i+1)).m = 0 from quantum_maximum.2.1 i]
    simp
  · simp_rw [prob, show ∀ i, axis.exp_val (ray i).M = 1 / Real.sqrt 5 from quantum_maximum.2.2]
    norm_num; have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hpos : 0 < Real.sqrt 5 := by positivity
    field_simp; nlinarith

end KCBSPentagonExamples
