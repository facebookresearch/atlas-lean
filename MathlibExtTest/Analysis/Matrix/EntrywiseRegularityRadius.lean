/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.EntrywiseRegularityRadius
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped Matrix.Norms.Elementwise

namespace EntrywiseRadiusTest

-- Entrywise perturbations of the identity reach singularity at 1/n rather than 1, the usual
-- Euclidean operator-norm radius. The statement also recovers the one-dimensional endpoint.
example (n : ℕ) : IsLeast {d : ℝ | ∃ E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    (1 + E).det = 0 ∧ ‖E‖ = d} ((n + 1 : ℝ)⁻¹) := by
  obtain ⟨s, _, h, _⟩ := Matrix.entrywise_regularity_radius
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (by simp)
  have habs (i : Fin (n + 1)) : |if s i then (1 : ℝ) else -1| = 1 := by
    cases hs : s i <;> norm_num
  simpa [habs] using h

private def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

-- On the two-dimensional shear, equal signs give 1 but opposite signs give 3, so testing
-- only the all-positive sign vector would overestimate the radius by a factor of three.
example : IsLeast {d : ℝ | ∃ E : Matrix (Fin 2) (Fin 2) ℝ, (shear + E).det = 0 ∧ ‖E‖ = d}
    (1 / 3) := by
  have hi : shear⁻¹ = !![1, -1; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [shear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  obtain ⟨s, hs, h, _⟩ := shear.entrywise_regularity_radius (by norm_num [shear, det_fin_two])
  let g (t : Fin 2 → Bool) := ∑ i, |(shear⁻¹ *ᵥ (fun j ↦ if t j then (1 : ℝ) else -1)) i|
  have h3 : g ![true, false] = 3 := by
    norm_num [g, hi, mulVec, dotProduct, Fin.sum_univ_two]
  have hub : g s ≤ 3 := by
    rcases Bool.dichotomy (s 0) with h0 | h0 <;> rcases Bool.dichotomy (s 1) with h1 | h1 <;>
      norm_num [g, hi, mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
  have hg : g s = 3 := le_antisymm hub (h3 ▸ hs ![true, false])
  change IsLeast _ (g s)⁻¹ at h
  simpa [hg, one_div] using h

-- An explicit minimizing perturbation of the shear: all four entries have magnitude 1/3.
example :
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![-(1/3), 1/3; 1/3, -(1/3)]
    (shear + E).det = 0 ∧ ∀ i j, |E i j| = 1/3 := by
  intro E
  constructor
  · norm_num [shear, E, det_fin_two]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [E]

end EntrywiseRadiusTest
