/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.MultivariableMRSummaryLikelihood
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Matrix WithLp MetaMathlibExt
open Domains.Biology.StatisticalGenetics.MultivariableMR

/- The two exposures and the outcome are distinct coordinates in equation (1). -/
example : summaryMean ![2, 3] ![5, 7] none = 31 ∧
    summaryMean ![2, 3] ![5, 7] (some 1) = 3 := by
  norm_num [summaryMean, dotProduct, Fin.sum_univ_two]

/- A zero design cannot identify an effect. -/
example : ¬ Function.Injective (fun b : Fin 1 → ℝ => fun j : Fin 2 =>
    summaryMean ((0 : Matrix (Fin 2) (Fin 1) ℝ) j) b) := by
  intro h
  have heq := h (a₁ := 0) (a₂ := 1) (by funext j t; cases t <;> simp [summaryMean])
  exact zero_ne_one (congrFun heq 0)

/- Table 2: the total response to a unit change is positive although the direct effect is negative. -/
example (x₁ x₂ x₃ u : ℝ) :
    ((3 / 10) * (x₁ + 1 / 2) + (-1 / 10) * (x₃ + 1) + u) -
      ((3 / 10) * x₁ + (-1 / 10) * x₃ + u) = 1 / 20 := by
  convert mediated_outcome_change (3 / 10) 0 (-1 / 10) (1 / 2) x₁ x₂ x₃ u 1 using 1 <;> ring

/- Without variants the likelihood is the empty product; no effect is distinguished. -/
example {K : ℕ} (e : Fin 0 → SamplingErrors (Option (Fin K))) (z ξ β) :
    summaryLikelihood e z ξ β = 1 := by simp [summaryLikelihood]
