/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CollisionScreenOrderGap
import Mathlib.Tactic

open InformationTheory Set

-- With spread two and half-strength partial rejection, the forward worst
-- value 25/18 is strictly smaller than the reverse-order witness 39/28.
example : let F := fun c m x : ℝ => x*(1+m+(1-c)*x)/(1-c+m+x)
    let step := fun c (z : ℝ × ℝ) => (F c z.2 z.1,F c z.1 z.2)
    let out := fun c d m => (step d (step c (m,(2:ℝ)))).2
    IsGreatest (out (1/2) 1 '' Icc (1:ℝ) 2) (25/18) ∧ 25/18<out 1 (1/2) 2 := by
  intro F step out
  have e := collision_screen_order_gap (1/2) 2 (by constructor <;> norm_num) (by norm_num)
  change IsGreatest (out (1/2) 1 '' Icc (1:ℝ) 2) _ ∧ _ at e
  have value : (1+F (1/2) 2 2)/2=25/18 := by norm_num [F]
  exact value ▸ e
