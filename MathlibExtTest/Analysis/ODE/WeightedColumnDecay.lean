/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.WeightedColumnDecay
import Mathlib.Tactic.NormNum

/-! A scalar diagonal term is not required to be nonnegative. -/

open Set MathlibExt.Analysis.ODE

example {z : ℝ → Unit → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun u => z u ()) (-2 * z t ()) t) :
    |z 1 ()| ≤ Real.exp (-2) * |z 0 ()| := by
  have hdec := weighted_l1_le_exp_of_column_sum (a := 0) (b := 1) (k := -2) (by norm_num)
    (w := fun _ : Unit => (1 : ℝ)) (fun _ => zero_lt_one) (A := fun _ _ _ => -2) (z := z)
    (by intro t ht i; cases i; simpa using h t ht)
    (by intro t ht i j hij; exact (hij (Subsingleton.elim _ _)).elim)
    (by intro t ht j; simp)
  simpa using hdec
