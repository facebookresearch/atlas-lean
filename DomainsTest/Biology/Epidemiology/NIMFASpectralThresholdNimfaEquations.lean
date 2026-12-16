/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.NIMFASpectralThresholdNimfaEquations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for the NIMFA equations and their steady states

On two adjacent vertices, the critical-rate trajectory `vᵢ(t) = 1 / (t + 2)` exercises both
solution directions and the two-sided derivative at zero. Uniform equilibria `1/2` at
`β = 2`, `δ = 1` and `-1` at `β = 1/2`, `δ = 1` exercise the steady-state formula for
interior occupancies and unrestricted real-valued states.

Source: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355,
https://doi.org/10.1007/s00285-020-01542-6, Section 1 (Definition 1 and equation (1), the
homogeneous NIMFA (4), and the steady state of Definition 2, equation (3)).
-/

namespace DomainsTest.Biology.NIMFASpectralThresholdNimfaEquations

open MathlibExt.Biology.Ecology Domains.Biology.NIMFASpectralThresholdNimfaEquations
open Matrix

private def edge : SimpleGraph (Fin 2) := ⊤

private noncomputable def trajectory (t : ℝ) : Fin 2 → ℝ := fun _ => (t + 2)⁻¹

open Classical in
private theorem trajectory_equations :
    ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => trajectory s i)
      (-1 * trajectory t i + 1 * (1 - trajectory t i) *
        ∑ j, edge.adjMatrix ℝ i j * trajectory t j) t := by
  intro t ht i
  have hden : t + 2 ≠ 0 := by linarith
  have h := ((hasDerivAt_id t).add_const 2).inv hden
  apply h.congr_deriv
  fin_cases i <;> norm_num [trajectory, edge, SimpleGraph.adjMatrix, Fin.sum_univ_two]
  all_goals field_simp
  all_goals ring

open Classical in
private theorem trajectory_solution :
    LevinsNetwork.IsSolution ((1 : ℝ) • edge.adjMatrix ℝ) (fun _ => 1) trajectory :=
  ((nimfa_equations edge 1 1 (by norm_num) (by norm_num)).1 trajectory).mpr
    trajectory_equations

open Classical in
example : HasDerivAt (fun s => trajectory s 0) (-1 / 4) 0 := by
  have h := ((nimfa_equations edge 1 1 (by norm_num) (by norm_num)).1
    trajectory).mp trajectory_solution 0 (by norm_num) 0
  convert h using 1; norm_num [trajectory, edge, SimpleGraph.adjMatrix, Fin.sum_univ_two]

open Classical in
example : ∀ i : Fin 2, (1 / 2 : ℝ) =
    1 - 1 / (1 + (2 / 1) * ∑ j, edge.adjMatrix ℝ i j * (1 / 2)) := by
  apply (nimfa_equations edge 2 1 (by norm_num) (by norm_num)).2 (fun _ => 1 / 2)
  funext i
  fin_cases i <;> norm_num [LevinsNetwork.field, edge, SimpleGraph.adjMatrix,
    mulVec, dotProduct, Fin.sum_univ_two, smul_apply]

open Classical in
example : ∀ i : Fin 2, (-1 : ℝ) =
    1 - 1 / (1 + ((1 / 2) / 1) * ∑ j, edge.adjMatrix ℝ i j * (-1)) := by
  apply (nimfa_equations edge (1 / 2) 1 (by norm_num) (by norm_num)).2 (fun _ => -1)
  funext i
  fin_cases i <;> norm_num [LevinsNetwork.field, edge, SimpleGraph.adjMatrix,
    mulVec, dotProduct, Fin.sum_univ_two, smul_apply]

end DomainsTest.Biology.NIMFASpectralThresholdNimfaEquations
