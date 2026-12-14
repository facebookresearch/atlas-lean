/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Actuarial.InvestmentReinsuranceRuin

/-!
# Tests for the ruin model with investment and proportional reinsurance

A claim has occurred by the time it is counted. With full retention the insurer pays every claim
in full, and with `cb 1 = 0` it pays no reinsurance premium. Under a probability measure every
survival probability is at most `1`, and the optimal survival probability is at least the
survival probability of any strategy.
-/

open MeasureTheory ProbabilityTheory Actuarial.InvestmentReinsuranceRuin
open scoped ENNReal NNReal

private theorem claimTime_le {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (i : ℕ) (ω : Ω) (t : ℝ≥0)
    (h : i + 1 ≤ N t ω) : claimTime N i ω ≤ t :=
  csInf_le (OrderBot.bddBelow _) h

private theorem retainedClaim_full {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (i : ℕ)
    (ω : Ω) : retainedClaim N X (fun _ _ ↦ 1) i ω = X i ω := by
  simp [retainedClaim]

private theorem reinsurancePremiumPaid_full {Ω : Type*} (cb : ℝ → ℝ≥0∞) (hcb : cb 1 = 0)
    (t : ℝ≥0) (ω : Ω) : reinsurancePremiumPaid cb (fun _ _ ↦ 1) t ω = 0 := by
  simp [reinsurancePremiumPaid, hcb]

private theorem survivalProbability_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ)
    (X : ℕ → Ω → ℝ) (W A b : ℝ≥0 → Ω → ℝ) (c μ σ u : ℝ) (cb : ℝ → ℝ≥0∞) :
    survivalProbability P F N X W A b c μ σ u cb ≤ 1 :=
  prob_le_one

private theorem survivalProbability_le_optimalSurvival {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ)
    (X : ℕ → Ω → ℝ) (W A b : ℝ≥0 → Ω → ℝ) (c μ σ u : ℝ) (cb : ℝ → ℝ≥0∞)
    (h : IsStrategy P F A b) :
    survivalProbability P F N X W A b c μ σ u cb ≤ optimalSurvival P F N X W c μ σ u cb :=
  le_iSup (fun p : {p : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ) // IsStrategy P F p.1 p.2} ↦
    survivalProbability P F N X W p.1.1 p.1.2 c μ σ u cb) ⟨(A, b), h⟩
