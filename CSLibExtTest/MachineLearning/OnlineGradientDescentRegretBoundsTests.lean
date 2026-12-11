/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OnlineGradientDescentRegretBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the regret bounds of projected online gradient descent

On `K = [0, 1] ⊆ ℝ`, the map `pyth` sends `y < 0` to `0`, fixes `[0, 1]`, sends `1 < y < 3/2` to `1`
and `y ≥ 3/2` to `1/2`. It takes values in `K` and is nonexpansive towards the points of `K`, but it
is not `1`-Lipschitz: `|pyth (3/2) - pyth (7/5)| = 1/2 > 1/10`. The regret bounds apply to it, with
the linear losses `f t x = x`, the subgradients `g t x = 1`, `D = 1` and `G = 1`.
-/

namespace CSLibExtTest.MachineLearning.OnlineGradientDescentRegretBounds

open Cslib.MachineLearning.OnlineGradientDescentAnytime
open Cslib.MachineLearning.OnlineGradientDescentRegretBounds
open scoped InnerProductSpace

/-- A map onto `[0, 1]` that is nonexpansive towards `[0, 1]` and not `1`-Lipschitz. -/
private noncomputable def pyth (y : ℝ) : ℝ :=
  if y < 0 then 0 else if y ≤ 1 then y else if y < 3 / 2 then 1 else 1 / 2

/-- `pyth` takes values in `[0, 1]`. -/
private theorem pyth_mem (y : ℝ) : pyth y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pyth
  split_ifs <;> constructor <;> linarith

/-- `pyth` is nonexpansive towards the points of `[0, 1]`. -/
private theorem pyth_nonexpansive (y : ℝ) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖pyth y - z‖ ≤ ‖y - z‖ := by
  rintro z ⟨hz0, hz1⟩
  simp only [Real.norm_eq_abs]
  have h1 := le_abs_self (y - z)
  have h2 := neg_abs_le (y - z)
  rw [abs_le]
  unfold pyth
  split_ifs <;> constructor <;> linarith

/-- `pyth` is not `1`-Lipschitz. -/
private theorem pyth_not_lipschitzWith : ¬ LipschitzWith 1 pyth := by
  intro h
  have hd := h.dist_le_mul (3 / 2) (7 / 5)
  have e1 : pyth (3 / 2) = 1 / 2 := by unfold pyth; norm_num
  have e2 : pyth (7 / 5) = 1 := by unfold pyth; norm_num
  rw [e1, e2, NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show (3 : ℝ) / 2 - 7 / 5 = 1 / 10 by norm_num,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at hd
  norm_num at hd

/-- `[0, 1]` has diameter at most `1`. -/
private theorem diam_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : ‖x - y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The constant `1` is a subgradient of the identity loss. -/
private theorem linear_sub (t : ℕ) (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ)
    (_ : y ∈ Set.Icc (0 : ℝ) 1) :
    (fun (_ : ℕ) (x : ℝ) => x) t x + ⟪(fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)) t x, y - x⟫_ℝ ≤
      (fun (_ : ℕ) (x : ℝ) => x) t y := by
  simp

/-- The subgradients have norm at most `1`. -/
private theorem grad_le (t : ℕ) (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖(fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)) t x‖ ≤ 1 := by
  simp

/-- With the map `pyth`, the regret against `0` over four rounds with the steps `1 / √(t + 1)` is
at most `1 · √4 / 2 + (√4 - 1/2)`, and with the constant step `1 / (1 · √4)` it is at most
`1 · 1 · √4`. -/
example :
    ∑ t ∈ Finset.range 4,
        (ogdIterVarying pyth (fun _ _ => (1 : ℝ)) (fun t => 1 / Real.sqrt ((t : ℝ) + 1)) 0 t -
          0) ≤
        1 ^ 2 * Real.sqrt ((4 : ℕ) : ℝ) / 2 + (Real.sqrt ((4 : ℕ) : ℝ) - 1 / 2) * 1 ^ 2 ∧
      ∑ t ∈ Finset.range 4,
          (ogdIterVarying pyth (fun _ _ => (1 : ℝ)) (fun _ => 1 / (1 * Real.sqrt ((4 : ℕ) : ℝ)))
            0 t - 0) ≤
        1 * 1 * Real.sqrt ((4 : ℕ) : ℝ) := by
  have h := ogd_regret_diameter_gradient (f := fun _ x => x) (g := fun _ _ => (1 : ℝ))
    pyth_mem pyth_nonexpansive diam_le linear_sub grad_le
    (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (T := 4) (by norm_num)
  exact ⟨h.1, h.2 one_pos one_pos⟩

/-- The comparators `0, 1, 0` have path length `2` over three rounds, and with the fixed step
`1/2` the dynamic regret is at most Zinkevich's `7 / (4 · 1/2) + 2 / (1/2) + 3 · (1/2) / 2`. -/
example :
    ∑ t ∈ Finset.range 3,
        (ogdIterVarying pyth (fun _ _ => (1 : ℝ)) (fun _ => 1 / 2) 0 t -
          (if t = 1 then (1 : ℝ) else 0)) ≤
      7 * 1 ^ 2 / (4 * (1 / 2)) + 2 * 1 / (1 / 2) + ((3 : ℕ) : ℝ) * (1 / 2) * 1 ^ 2 / 2 := by
  have hu : ∀ t, (if t = 1 then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := fun t => by
    split_ifs <;> norm_num
  have hL : ∑ t ∈ Finset.range (3 - 1),
      ‖(if t + 1 = 1 then (1 : ℝ) else 0) - (if t = 1 then (1 : ℝ) else 0)‖ ≤ 2 := by
    simp [Finset.sum_range_succ]
    norm_num
  have h := ogd_dynamic_regret_path_length (f := fun _ x => x) (g := fun _ _ => (1 : ℝ))
    pyth_mem pyth_nonexpansive diam_le linear_sub grad_le
    (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hu (T := 3) (by norm_num) hL
  exact (h.1 (1 / 2) (by norm_num)).2

#print axioms ogd_regret_diameter_gradient
#print axioms ogd_dynamic_regret_path_length

end CSLibExtTest.MachineLearning.OnlineGradientDescentRegretBounds
