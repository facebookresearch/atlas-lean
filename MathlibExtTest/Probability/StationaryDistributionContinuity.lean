/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StationaryDistributionContinuity
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section

/-!
# Tests for the continuity of a unique stationary distribution

* A two-state chain that moves from state `0` to each state with probability `1/2` and from
  state `1` to state `0` with probability `c x = 1 / (2 + x²)`. Its stationary distribution
  `(2 c x / (2 c x + 1), 1 / (2 c x + 1))` tends to `(1/2, 1/2)` as `x` tends to `0`, where the
  chain moves to each state with probability `1/2` and `(1/2, 1/2)` is its only stationary
  distribution.
-/

set_option autoImplicit false

open Matrix Filter Topology MathlibExt.Probability

namespace MathlibExtTest.Probability.StationaryDistributionContinuity

/-- The probability `c x = 1 / (2 + x²)` of moving from state `1` to state `0`. -/
noncomputable def c (x : ℝ) : ℝ := (2 + x ^ 2)⁻¹

/-- The chain: from state `0` to each state with probability `1/2`, from state `1` to state `0`
with probability `c x`. -/
noncomputable def chain (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; c x, 1 - c x]

/-- Its stationary distribution `(2 c x / (2 c x + 1), 1 / (2 c x + 1))`. -/
noncomputable def stat (x : ℝ) : Fin 2 → ℝ := ![2 * c x / (2 * c x + 1), 1 / (2 * c x + 1)]

theorem c_pos (x : ℝ) : 0 < c x := by
  unfold c
  positivity

theorem stat_nonneg (x : ℝ) (s : Fin 2) : 0 ≤ stat x s := by
  have := c_pos x
  fin_cases s <;> simp [stat] <;> positivity

theorem stat_sum (x : ℝ) : ∑ s, stat x s = 1 := by
  have := c_pos x
  simp only [stat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

theorem stat_vecMul (x : ℝ) : stat x ᵥ* chain x = stat x := by
  have := c_pos x
  funext t
  fin_cases t <;> simp [vecMul, dotProduct, stat, chain, Fin.sum_univ_two] <;> field_simp <;> ring

theorem stat_unique (v : Fin 2 → ℝ) (hv1 : ∑ s, v s = 1) (hvP : v ᵥ* chain 0 = v) :
    v = stat 0 := by
  have h0 : v 0 = v 0 * (1 / 2) + v 1 * c 0 := by
    simpa [vecMul, dotProduct, chain, Fin.sum_univ_two] using (congrFun hvP 0).symm
  have hc : c 0 = 1 / 2 := by norm_num [c]
  rw [hc] at h0
  rw [Fin.sum_univ_two] at hv1
  funext s
  fin_cases s <;> norm_num [stat, hc] <;> linarith

theorem chain_continuousAt (s t : Fin 2) : ContinuousAt (fun x => chain x s t) 0 := by
  have hc : ContinuousAt c 0 := by
    unfold c
    exact (continuousAt_const.add (continuousAt_id.pow 2)).inv₀ (by norm_num)
  fin_cases s <;> fin_cases t <;> simp [chain]
  · exact continuousAt_const
  · exact continuousAt_const
  · exact hc
  · exact continuousAt_const.sub hc

/-- The stationary distribution tends to `(1/2, 1/2)` at `x = 0`. -/
theorem tendsto_stat : Tendsto stat (𝓝 0) (𝓝 ![1 / 2, 1 / 2]) := by
  have h := tendsto_stationary_of_unique chain_continuousAt stat_nonneg stat_sum stat_vecMul
    fun v _ hv1 hvP => stat_unique v hv1 hvP
  have hstat0 : stat 0 = ![1 / 2, 1 / 2] := by
    funext s
    fin_cases s <;> norm_num [stat, c]
  rwa [hstat0] at h

end MathlibExtTest.Probability.StationaryDistributionContinuity
