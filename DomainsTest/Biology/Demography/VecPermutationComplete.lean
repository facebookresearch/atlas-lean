/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Domains.Biology.Demography.VecPermutationComplete

/-!
# Tests for `Domains.Biology.VecPermutationComplete`

Positive nonzero instantiations for all three public theorems (`vecPerm_spec`,
`ageStageProjection_blockLeslie`, `ageStage_marginals`), plus a sharp negative boundary test
showing that `hH` in `ageStageProjection_blockLeslie` cannot be dropped.
-/

namespace DomainsTest.Biology.Demography.VecPermutationComplete

open Matrix WantedExt.Biology.VecPermutationWanted
open scoped BigOperators Kronecker

/-- Positive nonzero test for `vecPerm_spec` on a `2 × 2` matrix. -/
example :
    let N : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => (i.val + 1 : ℝ) + 3 * (j.val : ℝ)
    vec Nᵀ = vecPerm 2 2 *ᵥ vec N ∧
    (vecPerm 2 2)ᵀ * vecPerm 2 2 = 1 ∧
    vecPerm 2 2 * (vecPerm 2 2)ᵀ = 1 := by
  intro N
  obtain ⟨hvec, h1, h2⟩ := vecPerm_spec 2 2
  exact ⟨hvec N, h1, h2⟩

/-- Positive nonzero test for `ageStageProjection_blockLeslie` on a `2 × 2` age-by-stage model,
checking the subdiagonal block `(1, 0)` and terminal survival corner `(1, 1)`. -/
example :
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j => of fun _ _ => (j.val + 1 : ℝ)
    let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j => of fun _ _ => (j.val + 2 : ℝ)
    let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ =>
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ : Fin 2 => 0) (fun _ => 1) +
        (of fun (a b : Fin 2) => if a.val + 1 = 2 ∧ b = a then (1 : ℝ) else 0)
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ =>
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ => 1) (fun _ => 0)
    ageStageProjection 2 2 U F D H (1, 0) (0, 1) = 1 ∧
    ageStageProjection 2 2 U F D H (1, 0) (1, 1) = 2 := by
  intro U F D H
  have h := ageStageProjection_blockLeslie 2 2 U F D H
    (fun j _ _ => by dsimp [U]; positivity)
    (fun j _ _ => by dsimp [F]; positivity)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [h 1 0 0 1]
    simp [U, MathlibExt.Biology.Ecology.Leslie.leslieMatrix]
  · rw [h 1 1 0 1]
    simp [U, MathlibExt.Biology.Ecology.Leslie.leslieMatrix]
    norm_num

/-- Positive nonzero test for `ageStage_marginals` on a `2 × 3` population matrix. -/
example :
    let N : Matrix (Fin 2) (Fin 3) ℝ := of fun i j => (i.val + 1 : ℝ) + 2 * (j.val : ℝ)
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ
      (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))) *ᵥ vec N = (fun p => ∑ i, N i p.1) ∧
    ((fun (_ : Fin 1) (_ : Fin 3) => (1 : ℝ)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ vec N = (fun p => ∑ j, N p.2 j) := by
  intro N
  obtain ⟨hage, hstage⟩ := ageStage_marginals 2 3
  exact ⟨hage N, hstage N⟩

/-- Negative boundary test for `ageStageProjection_blockLeslie`: dropping only `hH` (setting
`H = 0` while `hU`, `hF`, `hD` all hold) causes the block-Leslie identity to fail at `(0, 0)`. -/
example :
    let U : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ => of fun _ _ => 1
    let F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ => of fun _ _ => 2
    let D : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ =>
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ : Fin 2 => 0) (fun _ => 1) +
        (of fun (a b : Fin 2) => if a.val + 1 = 2 ∧ b = a then (1 : ℝ) else 0)
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    (∀ j i k, 0 ≤ U j i k) ∧
    (∀ j i k, 0 ≤ F j i k) ∧
    (∀ i, D i =
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ : Fin 2 => 0) (fun _ => 1) +
        (of fun (a b : Fin 2) => if a.val + 1 = 2 ∧ b = a then (1 : ℝ) else 0)) ∧
    ageStageProjection 1 2 U F D H (0, 0) (0, 0) ≠
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix
        (fun j => F j 0 0) (fun j => U j 0 0) 0 0 +
          (if (0 : Fin 2).val + 1 = 2 ∧ (0 : Fin 2) = 0 then U 0 0 0 else 0) := by
  intro U F D H
  refine ⟨fun _ _ _ => by simp [U], fun _ _ _ => by simp [F], fun _ => rfl, ?_⟩
  have hRHS :
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix
        (fun j => F j 0 0) (fun j => U j 0 0) 0 0 +
          (if (0 : Fin 2).val + 1 = 2 ∧ (0 : Fin 2) = 0 then U 0 0 0 else 0) = 2 := by
    simp [F, MathlibExt.Biology.Ecology.Leslie.leslieMatrix]
  have hLHS : ageStageProjection 1 2 U F D H (0, 0) (0, 0) = 0 := by
    simp only [ageStageProjection, H, Matrix.kronecker_zero, Finset.sum_const_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply, Matrix.single_apply, vecPerm, D, U,
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix, Matrix.add_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num
  rw [hLHS, hRHS]
  norm_num

end DomainsTest.Biology.Demography.VecPermutationComplete
