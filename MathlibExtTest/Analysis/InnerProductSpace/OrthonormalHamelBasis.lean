/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.OrthonormalHamelBasis

open OrthonormalHamelBasis

-- In real `ℓ²`, the chosen algebraic basis is not orthonormal; infinite dimensionality comes from
-- the canonical Hilbert basis.
example : ¬ Orthonormal ℝ (Module.Free.chooseBasis ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  apply not_orthonormal_basis
  intro h
  let B : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) B B.orthonormal.linearIndependent

-- The same over `ℂ`, for a basis indexed by an arbitrary type.
example {ι : Type} (b : Module.Basis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    (hV : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) : ¬ Orthonormal ℂ b :=
  not_orthonormal_basis hV b

-- Parseval's identity for a Hilbert basis recovers that basis from the converse.
example {ι : Type} (B : HilbertBasis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∃ b : HilbertBasis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2), ⇑b = ⇑B := by
  refine exists_hilbertBasis_of_parseval B.orthonormal fun f ↦ ?_
  have h := B.tsum_inner_mul_inner f f
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ∀ k, inner ℂ f (B k) * inner ℂ (B k) f = ((‖inner ℂ f (B k)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [← inner_conj_symm (B k) f, RCLike.mul_conj]
    push_cast
    rfl
  simp_rw [h'] at h
  rw [← Complex.ofReal_tsum] at h
  have h2 : ((∑' k, ‖inner ℂ f (B k)‖ ^ 2 : ℝ) : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [h]; push_cast; rfl
  exact (Complex.ofReal_injective h2).symm
