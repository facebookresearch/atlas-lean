/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.SoftmaxTemperature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the temperature limits of the softmax

* For the scores `q = (1, 1, 0)` the maximizers `0` and `1` tie: as `β → ∞` the weights of both
  tend to `1/2`, and that of `2` tends to `0`.
* For `q = (2, 0)` the weight of the unique maximizer tends to `1` as `β → ∞`.
* As `β → 0` every weight of `q = (1, 1, 0)` tends to `1/3`, and at `β = 0` it equals `1/3`.
-/

open Filter Topology
open Cslib.MachineLearning.Sampling

namespace CSLibExtTest.MachineLearning.Sampling.SoftmaxTemperatureTests

-- The scores `(1, 1, 0)`: two tied maximizers.
private noncomputable def tied : Fin 3 → ℝ := ![1, 1, 0]

private theorem tied_filter :
    (Finset.univ.filter fun k : Fin 3 => ∀ j, tied j ≤ tied k) = {0, 1} := by
  ext k
  fin_cases k <;> simp [tied, Fin.forall_fin_succ]

/-- With a tie, each maximizer's weight tends to `1/2` as `β → ∞`. -/
example : Tendsto (fun β => Real.softmax (fun j => β * tied j) 0) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_softmax_mul_atTop tied 0
  have hmax : ∀ j, tied j ≤ tied 0 := fun j => by fin_cases j <;> simp [tied]
  rw [ite_eq_left hmax, Finset.filter_congr_decidable, tied_filter] at h
  norm_num at h
  exact h

/-- The weight of a point that does not maximize tends to `0` as `β → ∞`. -/
example : Tendsto (fun β => Real.softmax (fun j => β * tied j) 2) atTop (𝓝 0) := by
  have h := tendsto_softmax_mul_atTop tied 2
  have hnot : ¬ ∀ j, tied j ≤ tied 2 := fun hall => by
    have := hall 0
    norm_num [tied] at this
  rwa [ite_eq_right hnot] at h

/-- A unique maximizer's weight tends to `1` as `β → ∞`. -/
example : Tendsto (fun β => Real.softmax (fun j => β * (![2, 0] : Fin 2 → ℝ) j) 0) atTop
    (𝓝 1) := by
  have h := tendsto_softmax_mul_atTop (![2, 0] : Fin 2 → ℝ) 0
  have hmax : ∀ j, (![2, 0] : Fin 2 → ℝ) j ≤ (![2, 0] : Fin 2 → ℝ) 0 := fun j => by
    fin_cases j <;> norm_num
  have hfilter : (Finset.univ.filter fun k : Fin 2 =>
      ∀ j, (![2, 0] : Fin 2 → ℝ) j ≤ (![2, 0] : Fin 2 → ℝ) k) = {0} := by
    ext k
    fin_cases k <;> simp [Fin.forall_fin_two]
  rw [ite_eq_left hmax, Finset.filter_congr_decidable, hfilter] at h
  norm_num at h
  exact h

/-- As `β → 0` every weight tends to `1/3`. -/
example : Tendsto (fun β => Real.softmax (fun j => β * tied j) 2) (𝓝 0) (𝓝 (1 / 3)) := by
  have h := tendsto_softmax_mul_nhds_zero tied 2
  norm_num at h
  exact h

/-- At `β = 0` the weights are exactly uniform. -/
example : Real.softmax (fun j => (0 : ℝ) * tied j) 2 = 1 / 3 := by
  norm_num [Real.softmax, Fin.sum_univ_three]

end CSLibExtTest.MachineLearning.Sampling.SoftmaxTemperatureTests
