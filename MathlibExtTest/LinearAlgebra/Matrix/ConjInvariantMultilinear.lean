/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.ConjInvariantMultilinear
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.ConjInvariantMultilinear

open Function

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace pairing `(A, B) ↦ tr (A * B)` as a bilinear (`2`-multilinear) map. -/
noncomputable def tracePairing : (Fin 2 → Matrix n n ℂ) →ₘₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap n ℂ ℂ).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin ℂ 2 (Matrix n n ℂ))

theorem tracePairing_apply (v : Fin 2 → Matrix n n ℂ) :
    tracePairing v = (v 0 * v 1).trace := by
  simp [tracePairing, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

-- Group invariance of the trace pairing gives, by the forward direction, the infinitesimal
-- identity `tr ([X, A] B) + tr (A [X, B]) = 0`.
example (X A B : Matrix n n ℂ) :
    ((X * A - A * X) * B).trace + (A * (X * B - B * X)).trace = 0 := by
  have hinv : ∀ (C : Matrix.GeneralLinearGroup n ℂ) (v : Fin 2 → Matrix n n ℂ),
      tracePairing (fun i => (C : Matrix n n ℂ) * v i *
        ((C⁻¹ : Matrix.GeneralLinearGroup n ℂ) : Matrix n n ℂ)) = tracePairing v := by
    intro C v
    simp only [tracePairing_apply]
    set c : Matrix n n ℂ := (C : Matrix n n ℂ)
    set ci : Matrix n n ℂ := ((C⁻¹ : Matrix.GeneralLinearGroup n ℂ) : Matrix n n ℂ)
    have hC : ci * c = 1 := by simp [c, ci]
    calc (c * v 0 * ci * (c * v 1 * ci)).trace = (c * (v 0 * v 1) * ci).trace := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ci c, hC, Matrix.one_mul]
      _ = (v 0 * v 1).trace := by
          rw [Matrix.trace_mul_cycle, hC, Matrix.one_mul]
  have h := MultilinearMap.sum_update_commutator_eq_zero_of_conj_invariant tracePairing hinv X
    ![A, B]
  simp [Fin.sum_univ_two, tracePairing_apply] at h
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  linear_combination h

omit [DecidableEq n] in
/-- The product of traces `(A, B) ↦ tr A * tr B` as a bilinear map. -/
noncomputable def traceProduct : (Fin 2 → Matrix n n ℂ) →ₘₗ[ℂ] ℂ :=
  (MultilinearMap.mkPiAlgebraFin ℂ 2 ℂ).compLinearMap fun _ => Matrix.traceLinearMap n ℂ ℂ

omit [DecidableEq n] in
theorem traceProduct_apply (v : Fin 2 → Matrix n n ℂ) :
    traceProduct v = (v 0).trace * (v 1).trace := by
  simp [traceProduct, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

-- The converse direction: since `tr [X, A] = 0`, the product of traces is invariant under
-- conjugation by every invertible matrix.
example {M : Matrix n n ℂ} (hM : M.det ≠ 0) (A B : Matrix n n ℂ) :
    (M * A * M⁻¹).trace * (M * B * M⁻¹).trace = A.trace * B.trace := by
  have hinf : ∀ (X : Matrix n n ℂ) (v : Fin 2 → Matrix n n ℂ),
      ∑ j, traceProduct (update v j (X * v j - v j * X)) = 0 := by
    intro X v
    simp [Fin.sum_univ_two, traceProduct_apply, Matrix.trace_mul_comm X]
  have h := MultilinearMap.conj_invariant_of_sum_update_commutator_eq_zero traceProduct hinf hM
    ![A, B]
  simpa [traceProduct_apply] using h

end MathlibExtTest.LinearAlgebra.Matrix.ConjInvariantMultilinear
