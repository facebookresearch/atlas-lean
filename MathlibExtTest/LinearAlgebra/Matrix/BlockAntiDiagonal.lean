/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for block anti-diagonal matrices `[[0, L], [M, 0]]`: a star with one node on one side
and two on the other (`L = (1 1)`, `M = (1 1)ᵀ`) is irreducible, with `ρ(L M) = ρ(M L) = 2` and
`ρ([[0, L], [M, 0]])² = 2`, so the hypothesis of the eigenvector theorem is satisfiable for
rectangular blocks (non-vacuity witness); with `1 × 1` zero blocks the matrix is reducible, as is
the `1 × 1` zero matrix `L M`; and a matrix with a zero row sends no positive vector to a positive
one. -/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.BlockAntiDiagonal

/-! ### A star: one node joined to two -/

/-- The `1 × 2` block `L = (1 1)`. -/
private def L : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

/-- The `2 × 1` block `M = (1 1)ᵀ`. -/
private def M : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

private theorem L_nonneg : ∀ i j, 0 ≤ L i j := by
  intro i j
  fin_cases i
  fin_cases j <;> simp [L]

private theorem M_nonneg : ∀ i j, 0 ≤ M i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [M]

private theorem L_mul_M : L * M = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [L, M, Matrix.mul_apply]

private theorem M_mul_L : M * L = !![1, 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L, M, Matrix.mul_apply]

/-- **Non-vacuity witness.** The star `[[0, L], [M, 0]]` is irreducible: `L M = (2)` and
`M L = [[1, 1], [1, 1]]` are positive, and no row of `L` or `M` vanishes. -/
theorem isIrreducible_star : (fromBlocks 0 L M 0).IsIrreducible := by
  have hpos : ∀ {k : Type} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ},
      (∀ i j, 0 < A i j) → A.IsIrreducible := fun hA =>
    (isIrreducible_iff_exists_pow_pos fun i j => (hA i j).le).2 fun i j =>
      ⟨1, one_pos, by simpa using hA i j⟩
  refine (isIrreducible_fromBlocks_zero₁₁_zero₂₂_iff L_nonneg M_nonneg).2 ⟨?_, ?_, ?_, ?_⟩
  · rw [L_mul_M]
    exact hpos fun i j => by fin_cases i; fin_cases j; norm_num
  · rw [M_mul_L]
    exact hpos fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  · exact fun i => ⟨0, by fin_cases i; simp [L]⟩
  · exact fun j => ⟨0, by fin_cases j <;> simp [M]⟩

/-- The spectral radius of `L M = (2)` is `2`. -/
theorem spectralRadius_L_mul_M : spectralRadius ℂ ((L * M).map (algebraMap ℝ ℂ)) = 2 := by
  rw [L_mul_M, spectralRadius, quasispectrum_eq_spectrum_union_zero, Matrix.spectrum_smul_one,
    Set.union_singleton, iSup_insert, iSup_singleton]
  simp

/-- `ρ(M L) = ρ(L M) = 2`, although `M L` is `2 × 2` and `L M` is `1 × 1`. -/
example : spectralRadius ℂ ((M * L).map (algebraMap ℝ ℂ)) = 2 := by
  rw [Matrix.map_mul, ← spectralRadius_mul_comm, ← Matrix.map_mul, spectralRadius_L_mul_M]

/-- `ρ([[0, L], [M, 0]])² = ρ(L M) = 2`. -/
example : spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ)) ^ 2 = 2 := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq, ← Matrix.map_mul, spectralRadius_L_mul_M]

/-- The spectral identity needs neither irreducibility nor nonnegativity: for `A = (1)` and
`B = (0)`, the nilpotent matrix `[[0, 1], [0, 0]]` has `ρ² = ρ(A B) = ρ(0) = 0`. -/
example : spectralRadius ℂ (fromBlocks 0 1 0 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) ^ 2 =
    0 := by
  rw [spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq, mul_zero, spectrum.spectralRadius_zero]

/-- The eigenvector theorem applies to the star: `L M` has a positive right eigenvector, and `M L` a
positive left one, for `ρ([[0, L], [M, 0]])²`. -/
example :
    (∃ x : Fin 1 → ℝ, (∀ i, 0 < x i) ∧ (L * M) *ᵥ x =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • x) ∧
    ∃ y : Fin 2 → ℝ, (∀ j, 0 < y j) ∧ y ᵥ* (M * L) =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • y :=
  have h := exists_pos_eigenvector_mul_of_isIrreducible_fromBlocks_zero₁₁_zero₂₂ isIrreducible_star
  ⟨h.1, h.2.2.2⟩

/-! ### Boundary cases -/

/-- With Mathlib's convention the `1 × 1` zero matrix is not irreducible: there is no path of
positive length from its index to itself. -/
example : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible := by
  intro h
  obtain ⟨k, hk, hpos⟩ := (isIrreducible_iff_exists_pow_pos h.nonneg).1 h 0 0
  rw [zero_pow hk.ne'] at hpos
  exact lt_irrefl 0 hpos

/-- With `1 × 1` zero blocks, `[[0, L], [M, 0]]` is reducible: no row of `L` has a positive
entry. -/
example : ¬ (fromBlocks 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).IsIrreducible := by
  intro h
  obtain ⟨j, hj⟩ := ((isIrreducible_fromBlocks_zero₁₁_zero₂₂_iff (fun _ _ => le_rfl)
    (fun _ _ => le_rfl)).1 h).2.2.1 0
  exact lt_irrefl 0 hj

/-- A nonnegative matrix with a zero row sends no positive vector to a positive one. -/
example : ¬ ∃ v : Fin 2 → ℝ, (∀ j, 0 < v j) ∧ ∀ i, 0 < (!![1, 0; 0, 0] *ᵥ v) i := by
  rw [exists_pos_mulVec_pos_iff fun i j => by fin_cases i <;> fin_cases j <;> norm_num]
  intro h
  obtain ⟨j, hj⟩ := h 1
  fin_cases j <;> simp at hj

/-- A nonnegative matrix with no zero row sends every positive vector to a positive one. -/
example (v : Fin 2 → ℝ) (hv : ∀ j, 0 < v j) : ∀ i, 0 < (!![1, 0; 1, 1] *ᵥ v) i :=
  (forall_pos_mulVec_pos_iff fun i j => by fin_cases i <;> fin_cases j <;> norm_num).2
    (fun i => ⟨0, by fin_cases i <;> norm_num⟩) v hv

end MathlibExtTest.LinearAlgebra.Matrix.BlockAntiDiagonal
