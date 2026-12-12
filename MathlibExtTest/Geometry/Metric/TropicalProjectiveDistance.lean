/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Metric.TropicalProjectiveDistance
import Mathlib.Tactic.NormNum

/-! # Checks for tropical distance on coordinate representatives -/

open TropicalProjective

example (x y : Bool → ℝ) : distance {true} (by simp) x y = 0 := by simp [distance]

example (a b : ℝ) : distance ({false, true} : Finset Bool) (by simp)
    (fun i => (if i then 3 else 0) + a) (fun _ => 0 + b) = 3 := by
  rw [distance_add_const _ _ (fun i : Bool => if i then (3 : ℝ) else 0) (fun _ => 0)]
  norm_num [distance, Finset.sup'_insert, Finset.inf'_insert]
