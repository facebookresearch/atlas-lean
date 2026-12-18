/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomTruthTableBias

open BooleanCube Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

-- For an unbiased truth-table generator the exceptional probability on three bits is at most 1/8.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : BoolCube 3 → Ω → ℝ) (meas : ∀ x, AEMeasurable (e x) μ) (ind : iIndepFun e μ)
    (bit : ∀ x, ∀ᵐ ω ∂μ, e x ω = 0 ∨ e x ω = 1) (mean : ∀ x, (∫ ω, e x ω ∂μ) = 1/2) :
    μ.real {ω | ∃ S : Finset (Fin 3), 2*Real.sqrt (3/2^3) ≤
      |boolFourierCoeff 3 (fun x => e x ω) S - (if S = ∅ then 1/2 else 0)|} ≤ 1/2^3 :=
  random_truth_table_bias μ (by decide) e meas ind bit (1/2) mean
