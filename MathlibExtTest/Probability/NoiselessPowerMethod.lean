/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoiselessPowerMethod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open MathlibExt.Probability.AngularSynchronizationShared
open Matrix Complex Filter Topology

-- A single compensating phase gives the convergence required by the spectral-start
-- formulation. No assumption that the initial vector is already feasible is needed.
example {n : ℕ} {z : Fin n → ℂ} (hz : IsPhaseVector z) (ω : Fin n × Fin n × Fin 2 → ℝ)
    (y : ℕ → Fin n → ℂ) (h0 : ∑ i, ‖y 0 i‖ ^ 2 = (n : ℝ))
    (hmax : ∀ v : Fin n → ℂ, ∑ i, ‖v i‖ ^ 2 = (n : ℝ) →
      quadForm (measurementMatrix z 0 ω) v ≤ quadForm (measurementMatrix z 0 ω) (y 0))
    (step : ∀ t i, y (t + 1) i =
      let a := (measurementMatrix z 0 ω *ᵥ y t) i
      if a = 0 then 1 else a / (‖a‖ : ℂ)) :
    IsUniqueOptimumUpToPhase (measurementMatrix z 0 ω) z ∧
      ∃ φ : ℝ, Tendsto (fun t => exp (φ * I) • y t) atTop (𝓝 z) := by
  have he : ∑ i, ‖z i‖ ^ 2 = (n : ℝ) := by simp [show ∀ i, ‖z i‖ = 1 from hz]
  obtain ⟨θ, hθ⟩ := noiseless_spectral_trajectory hz ω y h0 (hmax z he) step
  refine ⟨noiseless_unique_optimum hz ω, -θ, ?_⟩
  simp only [hθ, ofReal_neg, neg_mul, exp_neg, inv_smul_smul₀ (exp_ne_zero _)]
  exact tendsto_const_nhds

-- A nonspectral start concentrated on a single coordinate needs just one iteration.
example (y : ℕ → Fin 2 → ℂ) (h0 : y 0 = ![3, 0])
    (step : ∀ t i, y (t + 1) i =
      let a := (vecMulVec ![1, I] (star ![1, I]) *ᵥ y t) i
      if a = 0 then 1 else a / (‖a‖ : ℂ)) (t : ℕ) :
    y (t + 1) = ![1, I] := by
  have hz : IsPhaseVector ![1, I] := by
    intro i
    fin_cases i <;> simp
  have hc : star ![1, I] ⬝ᵥ y 0 = (3 : ℂ) := by
    rw [h0]
    simp [dotProduct, Fin.sum_univ_two]
  have h := noiseless_one_step hz y (by rw [hc]; norm_num) step t
  have ha : (3 : ℂ).arg = 0 := by
    exact Complex.arg_eq_zero_iff.mpr (by norm_num)
  simpa [hc, ha] using h
