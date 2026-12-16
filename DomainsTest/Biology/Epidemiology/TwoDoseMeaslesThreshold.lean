/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.TwoDoseMeaslesThreshold
import Mathlib.Tactic.NormNum

namespace TwoDoseMeaslesThresholdTest

open WantedExt.Biology.TwoDoseMeaslesThresholdWanted

/-- The denominator `D` of the disease-free state. -/
example (P : Params) : P.D = (P.η + P.μ) * (P.ρ + P.σ + P.μ) - P.ρ * P.η :=
  rfl

/-- The feasible region is the nonnegative part below the population size. -/
example (P : Params) (x : State) :
    x ∈ P.feasible ↔ (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 ≤ P.N :=
  Iff.rfl

/-- The disease-free state has no exposed and no infectious individuals. -/
example (P : Params) : P.diseaseFree 3 = 0 ∧ P.diseaseFree 4 = 0 := by
  simp [Params.diseaseFree]

-- The spectral-radius definition, not just an approximation to the displayed formula.
example : bangladesh.R0 = 1190400021461 / 535846000000 := by
  obtain ⟨_, _, _, _, _, _, _, _, formula, _⟩ :=
    diseaseFree_threshold bangladesh bangladesh_admissible
  rw [formula]
  norm_num [bangladesh, Params.D]

-- Without waning, the susceptible equilibrium is independent of the second-dose rate.
example : ({bangladesh with ρ := 0, σ := 1}).diseaseFree 0 =
    ({bangladesh with ρ := 0, σ := 2}).diseaseFree 0 := by
  norm_num [Params.diseaseFree, Params.D, bangladesh]

-- Quartering transmission in the fitted model puts it below threshold. Nearby feasible
-- forward solutions then converge to the disease-free equilibrium.
example : let P := {bangladesh with β := bangladesh.β / 4}
    ∃ r > 0, ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
      x 0 ∈ P.feasible → ‖x 0 - P.diseaseFree‖ < r →
      Filter.Tendsto x Filter.atTop (nhds P.diseaseFree) := by
  intro P
  have hP : P.Admissible := {bangladesh_admissible with β_pos := by norm_num [P, bangladesh]}
  obtain ⟨_, _, _, _, _, _, _, _, formula, _, below, _⟩ := diseaseFree_threshold P hP
  have hR : P.R0 < 1 := by rw [formula]; norm_num [P, bangladesh, Params.D]
  exact (below hR).2

-- The origin is on all five coordinate faces. Forward existence includes this boundary point.
example : ∃ x : ℝ → State, x 0 = 0 ∧ IsIntegralCurveOn x (fun _ => bangladesh.field) (Set.Ici 0) ∧
    ∀ t, 0 ≤ t → x t ∈ bangladesh.feasible := by
  obtain ⟨_, _, _, _, _, _, _, _, _, forward, _⟩ :=
    diseaseFree_threshold bangladesh bangladesh_admissible
  exact forward 0 (by norm_num [Params.feasible, bangladesh])

end TwoDoseMeaslesThresholdTest
