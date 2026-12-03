/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KinasePercentileScore
import Mathlib.Tactic.NormNum

/-!
# Tests for the percentile score of a kinase-substrate pair
-/

open Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix ProbabilityTheory

/-! The densitometry matrix `P₀`, randomized residues `R₀` and background `q₀` of the tests of
`KinaseSpecificityMatrix`, a flat kinase `P₁` whose specificity matrix is `1 / 2` everywhere, and
a reference set `ref₀` of four sites. `P₀` scores the reference sites `1`, `3 / 2`, `2` and `3`,
and `P₁` scores them `2`, `1`, `4` and `2`. -/

local notation "P₀" => (!![1, 2; 3, 2; 8, 4] : Matrix (Fin 3) (Fin 2) ℝ)
local notation "P₁" => (!![1, 1; 1, 1; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)
local notation "R₀" => ({0, 1} : Finset (Fin 3))
local notation "q₀" => (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ)
local notation "ref₀" => (![![0, 1], ![1, 1], ![0, 0], ![1, 0]] : Fin 4 → Fin 2 → Fin 3)

/-- `P₀` scores the peptide `(0, 0)` `2`, and three of the four reference scores `1`, `3 / 2`, `2`,
`3` are at most `2`, so its percentile score is `100 * 3 / 4 = 75`. -/
example : percentileScore P₀ R₀ q₀ ref₀ ![0, 0] = 75 := by
  rw [percentileScore, empCDF_eq_sum_div, Fin.sum_univ_four]
  norm_num [substrateScore, Fin.prod_univ_two]

/-- `P₀` scores the peptide `(2, 2)` `2 / (1 / 16) = 32`, above every reference score, so its
percentile score is `100`. -/
example : percentileScore P₀ R₀ q₀ ref₀ ![2, 2] = 100 := by
  rw [percentileScore, empCDF_eq_sum_div, Fin.sum_univ_four]
  norm_num [substrateScore, Fin.prod_univ_two]

/-- With an empty reference set the empirical distribution function is `0 / 0 = 0`, so the
percentile score is `0`. -/
example : percentileScore P₀ R₀ q₀ (![] : Fin 0 → Fin 2 → Fin 3) ![0, 0] = 0 := by
  simp [percentileScore, empCDF]

/-- Non-vacuity of clause 1 of `percentileScore_spec`: the percentile score of `(0, 0)` for `P₀`,
which is `75`, lies in `[0, 100]`. -/
example : percentileScore P₀ R₀ q₀ ref₀ ![0, 0] ∈ Set.Icc 0 100 :=
  (percentileScore_spec R₀ q₀ ref₀).1 P₀ ![0, 0]

/-- Clause 2 of `percentileScore_spec` for the panel `P₀`, `P₁`, with the raw scores of `P₀`
multiplied by `10` and those of `P₁` unchanged: comparing the percentile scores computed from the
reparametrized scores at `(0, 0)` is the same as comparing the percentile scores. -/
example : (100 * empCDF (fun i ↦ 10 * substrateScore P₀ R₀ q₀ (ref₀ i))
      (10 * substrateScore P₀ R₀ q₀ ![0, 0]) ≤
      100 * empCDF (fun i ↦ substrateScore P₁ R₀ q₀ (ref₀ i)) (substrateScore P₁ R₀ q₀ ![0, 0])) ↔
    percentileScore P₀ R₀ q₀ ref₀ ![0, 0] ≤ percentileScore P₁ R₀ q₀ ref₀ ![0, 0] := by
  refine (percentileScore_spec R₀ q₀ ref₀).2 2 ![P₀, P₁] ![(10 * ·), id] (fun k ↦ ?_) ![0, 0] 0 1
  fin_cases k
  · exact strictMono_mul_left_of_pos (by norm_num)
  · exact strictMono_id

/-- Why raw scores are not compared across kinases: at `(0, 0)`, `P₀` scores `2` and `P₁` scores
`4`, but multiplying the raw scores of `P₀` by `10` reverses that comparison (`20 > 4`), while the
percentile scores, `75` for `P₀` and `100` for `P₁`, keep their order. -/
example : substrateScore P₀ R₀ q₀ ![0, 0] < substrateScore P₁ R₀ q₀ ![0, 0] ∧
    substrateScore P₁ R₀ q₀ ![0, 0] < 10 * substrateScore P₀ R₀ q₀ ![0, 0] ∧
    percentileScore P₀ R₀ q₀ ref₀ ![0, 0] = 75 ∧ percentileScore P₁ R₀ q₀ ref₀ ![0, 0] = 100 := by
  simp only [percentileScore, empCDF_eq_sum_div, Fin.sum_univ_four]
  norm_num [substrateScore, Fin.prod_univ_two]
