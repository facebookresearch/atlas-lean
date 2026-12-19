/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.OncolyticVirusSpread
import Mathlib.Tactic.NormNum

/-!
# Tests for the oncolytic virus model

Concrete parameters `p = 1`, `q = 1`, `β = 2`, `K = 1`.
-/

open Domains.Biology.CancerGenomics.OncolyticVirusSpread

-- The coexistence state is `(1/2, 1/6)`: `qK/β = 1/2` and `pK(β − q)/(β(β + p)) = 1/6`.
example : interiorU 1 2 1 = 1 / 2 ∧ interiorI 1 1 2 1 = 1 / 6 := by
  unfold interiorU interiorI; norm_num

-- The field components are distinguished: at `(u, i) = (1/2, 1)` the uninfected rate is
-- `1/2 · (1 − 3/2) − 2 · 1/2 · 1 = −5/4`, the infected rate `2 · 1/2 · 1 − 1 = 0`.
example : fieldU 1 2 1 (1 / 2) 1 = -5 / 4 ∧ fieldI 1 2 1 (1 / 2) 1 = 0 := by
  unfold fieldU fieldI; norm_num

-- An off-equilibrium Jacobian with four distinct entries, so a transposed or permuted Jacobian is
-- detected: at `(u, i) = (1/2, 1/3)` the entries are `(1 − 5/6) − 1/2 − 2/3 = −1`,
-- `−(3/2)`, `2/3` and `0`.
example : jacobian 1 1 2 1 (1 / 2) (1 / 3) 0 0 = -1 ∧
    jacobian 1 1 2 1 (1 / 2) (1 / 3) 0 1 = -3 / 2 ∧
    jacobian 1 1 2 1 (1 / 2) (1 / 3) 1 0 = 2 / 3 ∧ jacobian 1 1 2 1 (1 / 2) (1 / 3) 1 1 = 0 := by
  simp [jacobian]; norm_num

-- At the coexistence state the trace is `−pq/β = −1/2` and the determinant `pq(β − q)/β = 1/2`.
example : (jacobian 1 1 2 1 (interiorU 1 2 1) (interiorI 1 1 2 1)).trace = -(1 * 1 / 2) :=
  trace_jacobian_interior 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)

example : (jacobian 1 1 2 1 (interiorU 1 2 1) (interiorI 1 1 2 1)).det = 1 * 1 * (2 - 1) / 2 :=
  det_jacobian_interior 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)

-- The interior infected coordinate is positive exactly when `β > q`.
example : 0 < interiorI 1 1 2 1 :=
  (interiorI_pos_iff 1 1 2 1 one_pos two_pos one_pos).mpr one_lt_two

example : ¬ 0 < interiorI 1 3 2 1 := fun h =>
  absurd ((interiorI_pos_iff 1 3 2 1 one_pos two_pos one_pos).mp h) (by norm_num)

-- The dispersion rule at `D = 1`, `r = 1`: speed `3 ≥ 2` has a positive root, speed `1 < 2` has
-- none.
example : ∃ l : ℝ, 0 < l ∧ 1 * l ^ 2 - 3 * l + 1 = 0 :=
  (exists_pos_root_iff (D := 1) (r := 1) (c := 3) one_pos one_pos).mpr (by
    rw [mul_one, Real.sqrt_one]; norm_num)

example : ¬ ∃ l : ℝ, 0 < l ∧ 1 * l ^ 2 - 1 * l + 1 = 0 := fun h => by
  have := (exists_pos_root_iff (D := 1) (r := 1) (c := 1) one_pos one_pos).mp h
  rw [mul_one, Real.sqrt_one] at this
  norm_num at this

-- The sharp front of the scalar degenerate equation at `p = 2`, `D = 4`, `K = 1`: decay rate
-- `√(2/8) = 1/2` and speed `√(4 · 2/2) = 2`, so the two are distinguished.
private theorem rate24 : sharpRate 2 4 = 1 / 2 := by
  unfold sharpRate
  rw [show (2 : ℝ) / (2 * 4) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

example : sharpSpeed 2 4 = 2 := by
  unfold sharpSpeed
  rw [show (4 : ℝ) * 2 / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- A nonzero profile value behind the edge, `1 − exp(−1/2)` at `ξ = −1`, and the edge value `0`.
example : sharpFront 2 1 4 (-1) = 1 - Real.exp (-(1 / 2)) := by
  unfold sharpFront sharpProfile
  rw [rate24]
  norm_num

example : sharpFront 2 1 4 0 = 0 := by
  unfold sharpFront sharpProfile
  simp

-- The front vanishes ahead of the edge and is positive behind it.
example : sharpFront 2 1 4 1 = 0 ∧ 0 < sharpFront 2 1 4 (-1) :=
  ⟨(sharpFront_support 2 1 two_pos one_pos (by norm_num) 1).1 zero_le_one,
    (sharpFront_support 2 1 two_pos one_pos (by norm_num) (-1)).2 (by norm_num)⟩
