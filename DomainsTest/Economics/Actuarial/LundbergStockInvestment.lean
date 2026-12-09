/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Actuarial.LundbergStockInvestment

/-!
# Tests for the ruin model with investment in a stock

With no claims by time `t` the reserve is `x + c * t`. Under a probability measure every ruin
probability is at most `1`, and the optimal ruin probability is at most the ruin probability
of any admissible strategy.
-/

open MeasureTheory ProbabilityTheory Actuarial.LundbergStockInvestment
open scoped ENNReal NNReal

private theorem reserve_of_no_claims {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (c x : ℝ) (t : ℝ≥0) (ω : Ω) (h : N t ω = 0) :
    reserve N X c x t ω = x + c * t := by
  simp [reserve, h]

private theorem ruinProbability_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ)
    (X : ℕ → Ω → ℝ) (W K : ℝ≥0 → Ω → ℝ) (c a b x : ℝ) :
    ruinProbability P F N X W K c a b x ≤ 1 :=
  prob_le_one

private theorem optimalRuinProbability_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (W K : ℝ≥0 → Ω → ℝ) (c a b x : ℝ) (hK : Admissible P F K) :
    optimalRuinProbability P F N X W c a b x ≤ ruinProbability P F N X W K c a b x :=
  iInf_le (fun K' : {K' : ℝ≥0 → Ω → ℝ // Admissible P F K'} ↦
    ruinProbability P F N X W K'.val c a b x) ⟨K, hK⟩
