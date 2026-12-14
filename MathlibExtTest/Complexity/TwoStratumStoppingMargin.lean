/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoStratumStoppingMargin
import Mathlib.Tactic

-- Upper and lower absorbing boundaries. Count actual surviving walk prefixes
-- by extending weighted steps; paths absorbed before the requested step are lost.
private def hit (k w : ℕ) : ℕ → ℕ → ℕ
  | 0,h => if h=2*k then 1 else 0
  | n+1,h => if h=0 ∨ h≥2*k then 0 else w*hit k w n (h+1)+hit k w n (h-1)
private def cross (k x y : ℕ) :=
  ((hit k x (k+2) k*hit k y k k*(1+y)^2:ℕ):ℚ)/(hit k x k k*hit k y (k+2) k*(1+x)^2:ℕ)

example : cross 2 4 9=16/9 ∧ cross 4 2 3=32/27 ∧ cross 4 2 3<cross 2 4 9 := by
  norm_num [cross,hit]
