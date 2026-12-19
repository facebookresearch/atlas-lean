/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianRectangleKLCenter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (l h a : ℝ) (pl : 0<l) (lh : l<h) (pa : 0≤a)
    (wide : h≤l+a^2) :
    let K := fun s v : ℝ => (log v-log s+(s+a^2)/v-1)/2
    K h (l+a^2)≠K l (l+a^2) := by
  intro K; obtain ⟨_,_,less,all⟩ := gaussian_rectangle_kl_center a l h pa pl lh
  have pv : 0<l+a^2 := by positivity
  have crit := (all 0 (l+a^2) pv).2.2.2
  have lt := less.trans_le wide
  rw [max_eq_right lt.le] at crit; simp only [sub_zero] at crit
  intro eq; exact lt.not_ge (crit.mp eq.symm)
