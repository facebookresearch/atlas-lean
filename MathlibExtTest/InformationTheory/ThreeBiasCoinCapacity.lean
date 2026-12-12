/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeBiasCoinCapacity
import Mathlib.Tactic

open Real InformationTheory

-- Disallowing the fair input makes the optimum strictly smaller, no matter how
-- the two deterministic coins are mixed. The full capacity exceeds one bit.
example : let I := fun x y z : ℝ => negMulLog (x+z/4) + negMulLog (y+z/4) +
      2 * negMulLog (z/4) - z * log 4
    log 2 < I (15/34) (15/34) (2/17) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, I x (1-x) 0 < I (15/34) (15/34) (2/17) := by
  intro I
  have top : I (15/34) (15/34) (2/17) = log (17/8) := three_bias_coin_capacity.1
  rw [top]; refine ⟨log_lt_log (by norm_num) (by norm_num),?_⟩
  intro x hx; have h := three_bias_coin_capacity.2 x (1-x) 0 hx.1 (sub_nonneg.mpr hx.2)
    le_rfl (by ring)
  exact lt_of_le_of_ne h.1 fun e => by have := (h.2.mp e).2.2; norm_num at this
