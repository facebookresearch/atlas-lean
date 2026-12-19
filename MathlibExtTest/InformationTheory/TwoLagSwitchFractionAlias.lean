/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoLagSwitchFractionAlias
import Mathlib.Tactic

open InformationTheory

-- Equal two- and three-lag readings from persistence 1/2 and −1/3 need not
-- mean equal lag-four readings.
example : let D := fun (c r : ℝ) (n : ℕ) => c*(1-r^n)
    D (1/2) (1/2) 2=D (27/64) (-1/3) 2 ∧ D (1/2) (1/2) 3=D (27/64) (-1/3) 3 ∧
      D (1/2) (1/2) 4≠D (27/64) (-1/3) 4 := by
  intro D
  have h := two_lag_switch_fraction_alias (1/2) (27/64) (1/2) (-1/3) (by norm_num)
    (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
  have same := h.2.2.1.mpr (Or.inr (by constructor <;> norm_num))
  refine ⟨same.1,same.2,?_⟩; intro eq
  have impossible := (h.2.2.2.mp ⟨same.1,same.2,eq⟩).2; norm_num at impossible
