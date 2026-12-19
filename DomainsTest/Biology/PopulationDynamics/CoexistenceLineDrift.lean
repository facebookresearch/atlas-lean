/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.CoexistenceLineDrift
import Mathlib.Tactic.NormNum

/-!
# Tests for the coexistence-line drift
-/

open Domains.Biology.PopulationDynamics.CoexistenceLineDrift

-- At `q = 1/2`, `d = 0` is on the line `d = 2q − 1`, so both drift components vanish.
example : driftD (1 / 2) 0 (1 / 3) = 0 := driftD_eq_zero_of_mem (by norm_num)

example : driftM (1 / 2) 0 (1 / 3) = 0 := driftM_eq_zero_of_mem (by norm_num)

-- At `q = 3/4` the line is `d = 1/2`; the point `(1/4, 1/2)` is off it and has `b_d = 7/60`.
example : driftD (3 / 4) (1 / 4) (1 / 2) = 7 / 60 := by
  unfold driftD; norm_num

-- The generalist share decreases at `q = 3/4`, `(d, m) = (1/4, 1/2)`.
example : driftM (3 / 4) (1 / 4) (1 / 2) < 0 := by rw [driftM_example]; norm_num

-- On the line, the Lyapunov derivative is `0`.
example : 2 * ((1 / 2 : ℝ) - 2 * (3 / 4) + 1) * driftD (3 / 4) (1 / 2) (1 / 4)
    + 0 * driftM (3 / 4) (1 / 2) (1 / 4) = 0 := by
  rw [driftD_eq_zero_of_mem (by norm_num)]; norm_num
