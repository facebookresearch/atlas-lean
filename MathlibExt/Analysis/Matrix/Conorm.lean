/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed

/-!
# The co-norm of a real square matrix

For a square real matrix `M` acting on `Fin n → ℝ` with the sup norm, the co-norm is the
infimum of `‖M *ᵥ x‖` over the vectors `x` with `‖x‖ = 1`. In dimension `0` there is no
such vector, and the co-norm is `0`.

## Main definitions

* `MathlibExt.Matrix.conorm`: the co-norm of a square real matrix.

## References

* S. J. Schreiber, *A dynamical trichotomy for structured populations experiencing positive
  density-dependence in stochastic environments*, arXiv:1701.08443v1, Section 2, where the
  co-norm enters assumption A5.
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.Matrix

/-- **Co-norm of a square real matrix.** The co-norm of `M` is the infimum of `‖M *ᵥ x‖` over
the vectors `x : Fin n → ℝ` with sup norm `‖x‖ = 1`. When `n = 0` there is no such vector, and
the co-norm is the infimum of the empty set, `0`. -/
noncomputable def conorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : Fin n → ℝ, ‖x‖ = 1 ∧ ‖M *ᵥ x‖ = y}

theorem conorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ conorm M := by
  apply Real.sInf_nonneg
  rintro y ⟨x, -, rfl⟩
  exact norm_nonneg _

theorem conorm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ} (hx : ‖x‖ = 1) :
    conorm M ≤ ‖M *ᵥ x‖ :=
  csInf_le ⟨0, by rintro y ⟨x, -, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx, rfl⟩

theorem conorm_of_dim_zero (M : Matrix (Fin 0) (Fin 0) ℝ) : conorm M = 0 := by
  have h : {y : ℝ | ∃ x : Fin 0 → ℝ, ‖x‖ = 1 ∧ ‖M *ᵥ x‖ = y} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, -⟩
    rw [Subsingleton.elim x 0, norm_zero] at hx
    exact zero_ne_one hx
  rw [conorm, h, Real.sInf_empty]

theorem conorm_one {n : ℕ} [NeZero n] : conorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h : {y : ℝ | ∃ x : Fin n → ℝ, ‖x‖ = 1 ∧ ‖(1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x‖ = y} =
      {1} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, _root_.Matrix.one_mulVec]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · rintro rfl
      exact ⟨fun _ => 1, by simp, by simp⟩
  rw [conorm, h, csInf_singleton]

end MathlibExt.Matrix
