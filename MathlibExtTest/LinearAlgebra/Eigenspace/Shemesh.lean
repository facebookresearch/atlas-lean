/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.Shemesh
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

open Matrix

namespace MathlibExtTest.LinearAlgebra.Eigenspace.Shemesh

-- In order two the test is just singularity of the first commutator, not global commutation.
example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ (v : Fin 2 → ℂ) (a b : ℂ), v ≠ 0 ∧ A *ᵥ v = a • v ∧ B *ᵥ v = b • v) ↔
      (A * B - B * A).det = 0 := by
  rw [exists_common_eigenvector_iff_shemeshSubspace_ne_bot]
  have h : A.shemeshSubspace B = (A * B - B * A).mulVecLin.ker := by
    ext v
    simp only [shemeshSubspace, Submodule.mem_iInf]
    constructor
    · intro hv; simpa using hv 0 0
    · intro hv i j; fin_cases i; fin_cases j; simpa using hv
  rw [h, ne_eq, LinearMap.ker_eq_bot]; change ¬ Function.Injective (A * B - B * A).mulVec ↔ _
  rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

-- In order three the first commutator can have a nontrivial kernel while the pair has no
-- common eigenvector. The (2,1) power commutator already removes the remaining line.
example : let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, 1, 2]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0,1,0; 1,0,1; 0,1,0]
    (∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (A*B-B*A) *ᵥ v = 0) ∧
    ¬ (∃ (v : Fin 3 → ℂ) (a b : ℂ), v ≠ 0 ∧ A *ᵥ v = a • v ∧ B *ᵥ v = b • v) := by
  intro A B
  let C₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0,-1,0; 1,0,-1; 0,1,0]
  let C₂ : Matrix (Fin 3) (Fin 3) ℂ := !![0,-1,0; 1,0,-3; 0,3,0]
  have entry (q : Fin 3 → ℂ) (i j : Fin 3) :
      (diagonal q * B - B * diagonal q) i j = (q i - q j) * B i j := by
    change (diagonal q * B) i j - (B * diagonal q) i j = _
    rw [diagonal_mul, mul_diagonal]; ring
  have hc₁ : A*B-B*A = C₁ := by
    apply Matrix.ext; intro i j; dsimp only [A]; rw [entry]
    fin_cases i <;> fin_cases j <;> norm_num [B, C₁]
  have hc₂ : A^2*B-B*A^2 = C₂ := by
    apply Matrix.ext; intro i j; dsimp only [A]; rw [diagonal_pow, entry]
    fin_cases i <;> fin_cases j <;> norm_num [B, C₂]
  constructor
  · refine ⟨![1,0,1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    rw [hc₁]; ext i; fin_cases i <;> norm_num [C₁, mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [exists_common_eigenvector_iff_shemeshSubspace_ne_bot, not_not]
    rw [Submodule.eq_bot_iff]
    intro v hv
    simp only [shemeshSubspace, Submodule.mem_iInf] at hv
    have he := hv (0 : Fin 2) (0 : Fin 2)
    have hf := hv (1 : Fin 2) (0 : Fin 2)
    change (A^1 * B^1 - B^1 * A^1) *ᵥ v = 0 at he
    change (A^2 * B^1 - B^1 * A^2) *ᵥ v = 0 at hf
    rw [pow_one, pow_one, hc₁] at he
    rw [pow_one, hc₂] at hf
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun hf 1
    norm_num [C₁, C₂, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    funext i; fin_cases i
    · change v 0 = 0; linear_combination (3*h1-h2)/2
    · exact h0
    · change v 2 = 0; linear_combination (h1-h2)/2

-- In order one both exponent ranges are empty, but the space is nonzero.
example (A B : Matrix (Fin 1) (Fin 1) ℂ) :
    ∃ (v : Fin 1 → ℂ) (a b : ℂ), v ≠ 0 ∧ A *ᵥ v = a • v ∧ B *ᵥ v = b • v := by
  rw [exists_common_eigenvector_iff_shemeshSubspace_ne_bot]
  simp [shemeshSubspace]

end MathlibExtTest.LinearAlgebra.Eigenspace.Shemesh
