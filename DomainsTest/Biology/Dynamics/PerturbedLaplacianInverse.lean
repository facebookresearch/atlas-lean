/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.PerturbedLaplacianInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the inverse of a perturbed Laplacian

A two-vertex digraph with the single edge `0 → 1` is not strongly connected; degradation at
vertex `1` makes its perturbed Laplacian non-singular, and the sign conclusion still applies.
Its inverse is computed explicitly and is entrywise nonpositive, with one zero entry, so the
strict sign needs strong connectivity.
-/

namespace DomainsTest.Biology.Dynamics.PerturbedLaplacianInverse

open Matrix
open WantedExt.Biology.PerturbedLaplacianInverseWanted

/-- The column-convention Laplacian of the single edge `0 → 1` with label `1`. -/
private def edgeLaplacian : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 1, 0]

/-- Degradation only at vertex `1`. -/
private def degradation : Fin 2 → ℝ := ![0, 1]

private def perturbed : Matrix (Fin 2) (Fin 2) ℝ := edgeLaplacian - diagonal degradation

private theorem perturbed_eq : perturbed = !![-1, 0; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturbed, edgeLaplacian, degradation]

private theorem isRateMatrix_edgeLaplacian :
    ProbabilityTheory.IsRateMatrix edgeLaplacianᵀ := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [edgeLaplacian]
  · fin_cases i <;> simp [edgeLaplacian, Fin.sum_univ_two]

private theorem isUnit_perturbed : IsUnit perturbed := by
  rw [isUnit_iff_isUnit_det, perturbed_eq, det_fin_two_of]
  norm_num

/-- The first conclusion needs no strong connectivity. -/
example : ∀ i j, (perturbed⁻¹) i j ≤ 0 :=
  (inverse_nonpos edgeLaplacian perturbed degradation isRateMatrix_edgeLaplacian
    (fun i => by fin_cases i <;> simp [degradation]) rfl isUnit_perturbed).1

/-- The inverse, computed directly: its entry `(0, 1)` vanishes. -/
example : perturbed⁻¹ = !![-1, 0; -1, -1] := by
  rw [perturbed_eq, inv_def, det_fin_two_of, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

end DomainsTest.Biology.Dynamics.PerturbedLaplacianInverse
