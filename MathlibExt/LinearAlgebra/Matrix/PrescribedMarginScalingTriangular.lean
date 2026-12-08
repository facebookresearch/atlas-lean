/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScaling

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# A triangular example of alternating margin scaling

Sinkhorn and Knopp, *Concerning nonnegative matrices and doubly stochastic matrices*,
Pacific J. Math. 21 (1967), p. 344, give the general convergence theorem for matrices with
support (a positive diagonal). We compute the complete cycles and their limit directly for
this two-by-two example, without invoking the general theorem.

<https://msp.org/pjm/1967/21-2/pjm-v21-n2-p14-s.pdf>
-/

@[expose] public section

open Filter Topology

namespace SinkhornMargins

-- The positive bottom-right entry becomes one in the row step, so its initial value cancels.
private lemma unitCycle_upperTriangular {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    scaleColumns (scaleRows (!![1, x; 0, y] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1))
      (fun _ => 1) = !![1, x / (1 + 2 * x); 0, 1 - x / (1 + 2 * x)] := by
  have hrow : 1 + x ≠ 0 := ne_of_gt (by positivity)
  have hden : 1 + 2 * x ≠ 0 := ne_of_gt (by positivity)
  have hrows : scaleRows (!![1, x; 0, y] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1) =
      !![1 / (1 + x), x / (1 + x); 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleRows, rowTotals, Fin.sum_univ_two, hy.ne', div_eq_mul_inv, mul_comm]
  have hcol : x / (1 + x) + 1 = (1 + 2 * x) / (1 + x) := by
    field_simp [hrow]
    ring
  rw [hrows]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleColumns, colTotals, Fin.sum_univ_two, hcol, div_mul_eq_mul_div, hrow, hden]
  all_goals field_simp [hrow, hden]
  ring

-- `k + 1` complete cycles leave upper-right entry `1 / (2 * (k + 1) + 1)`.
private lemma marginScalingTable_upperTriangular_succ (k : ℕ) :
    marginScalingTable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ => 1) (fun _ => 1) (k + 1) =
      !![1, 1 / (2 * (k : ℝ) + 3); 0, 1 - 1 / (2 * (k : ℝ) + 3)] := by
  induction k with
  | zero =>
    rw [marginScalingTable_succ, marginScalingTable_zero]
    convert unitCycle_upperTriangular (x := 1) (y := 1) zero_lt_one zero_lt_one using 1
    norm_num
  | succ k ih =>
    have hd : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    have hx : 0 < 1 / (2 * (k : ℝ) + 3) := one_div_pos.mpr hd
    have hy : 0 < 1 - 1 / (2 * (k : ℝ) + 3) := by
      apply sub_pos.mpr
      apply (div_lt_iff₀ hd).mpr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnext : (1 / (2 * (k : ℝ) + 3)) / (1 + 2 * (1 / (2 * (k : ℝ) + 3))) =
        1 / (2 * ((k + 1 : ℕ) : ℝ) + 3) := by
      push_cast
      field_simp [hd.ne']
      ring
    rw [marginScalingTable_succ, ih, unitCycle_upperTriangular hx hy, hnext]

/-- Starting from the triangular matrix with rows $(1,1)$ and $(0,1)$, alternating row and column
normalization to unit margins converges to the identity. The limit loses the upper-right entry
of the original support. -/
theorem marginScalingTable_upperTriangular_tendsto_one :
    Tendsto
      (marginScalingTable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ => 1) (fun _ => 1))
      atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [marginScalingTable_upperTriangular_succ]
  have hden : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 3) atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith [Nat.cast_nonneg (α := ℝ) k])
      tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 3)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have hy : Tendsto (fun k : ℕ => 1 - 1 / (2 * (k : ℝ) + 3)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hx
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · simp
  · simpa using hx
  · simp
  · simpa using hy

end SinkhornMargins
