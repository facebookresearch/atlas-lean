/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OpinionBetaEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Boundary and moment checks for the opinion-only beta equilibrium. -/

open Filter MeasureTheory OpinionFokkerPlanck ProbabilityTheory Set
open scoped Topology

-- At `m = 0, ν = 1`, both shape parameters are `1`: the density is uniform on the interior.
example {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) : betaEquilibriumDensity 0 1 w = 1 / 2 := by
  have hx : 0 < (1 + w) / 2 ∧ (1 + w) / 2 < 1 := by
    constructor <;> linarith [hw.1, hw.2]
  norm_num [betaEquilibriumDensity, betaPDFReal, beta, hx, Real.Gamma_one,
    show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one]

-- Values assigned at the endpoints are not the interior density's boundary traces.
example : betaEquilibriumDensity (1 / 2) 2 (-1) = 0 ∧
    betaEquilibriumDensity (1 / 2) 2 1 = 0 := by
  norm_num [betaEquilibriumDensity, betaPDFReal]

-- The full bracket uses `σSq / 2`, and its drift term has the opposite sign to the flux.
example : fluxBracket 1 2 0 (fun _ => 1) (1 / 2) = -(1 / 2) := by
  have h : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-1) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).pow 2).const_sub 1
  simp only [fluxBracket, mul_one, sub_zero, h.deriv]
  norm_num

-- An asymmetric case with both shape parameters below `1`: the two flux traces still vanish.
example :
    let j := fluxBracket 2 4 (1 / 2) (betaEquilibriumDensity (1 / 2) 2)
    Tendsto j (𝓝[Ioo (-1 : ℝ) 1] (-1)) (𝓝 0) ∧
      Tendsto j (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 0) := by
  obtain ⟨_, _, hleft, hright, _⟩ := beta_equilibrium (compromise := 2) (σSq := 4) (m := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num [mem_Ioo])
  norm_num at hleft hright ⊢
  exact ⟨hleft, hright⟩

example : (∫ w in Icc (-1 : ℝ) 1, w * betaEquilibriumDensity (1 / 2) 2 w) = 1 / 2 ∧
    (∫ w in Icc (-1 : ℝ) 1, w ^ 2 * betaEquilibriumDensity (1 / 2) 2 w) = 5 / 8 := by
  obtain ⟨_, _, _, _, _, hmean, hsq⟩ := beta_equilibrium (compromise := 2) (σSq := 4) (m := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num [mem_Ioo])
  norm_num at hmean hsq ⊢
  exact ⟨hmean, hsq⟩
