/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.QuadraticCostEquilibrium

/-!
# Tests for the two-agent market with quadratic trading costs

The zero process is in `H²`, a zero trading rate keeps the initial position, the objective with
costs at a zero trading rate is the frictionless objective at the constant initial position, and
equal risk aversions `2` give `γ̄ = 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExt.Probability.Finance.QuadraticCostEquilibrium

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

example (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    IsHTwo P F T (fun _ _ ↦ 0) :=
  ⟨isProgressive_const F 0, by simp⟩

example (x : ℝ) (t : ℝ≥0) (ω : Ω) : positionOfRate x (fun _ _ ↦ 0) t ω = x := by
  simp [positionOfRate]

-- At a zero trading rate the cost term vanishes and the position stays at `x`.
example (P : Measure Ω) (T : ℝ≥0) (μ σ β : ℝ≥0 → Ω → ℝ) (γ c x : ℝ) :
    costObjective P T μ σ β γ c x (fun _ _ ↦ 0) =
      frictionlessObjective P T μ σ β γ (fun _ _ ↦ x) := by
  simp [costObjective, frictionlessObjective, positionOfRate]

example {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} (E : TwoAgentEconomy P F) (h₀ : E.γ 0 = 2)
    (h₁ : E.γ 1 = 2) : harmonicRiskAversion E = 1 := by
  simp only [harmonicRiskAversion, h₀, h₁]
  norm_num

end MathlibExt.Probability.Finance.QuadraticCostEquilibrium
