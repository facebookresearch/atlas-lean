/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PooledRecommendation
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.PooledRecommendation

-- Different signals have opposite unique best replies, so a constant response loses one unit.
private def p (i a : Bool) : ℝ := if i=a then 1 else 0
example : (∑ i, p i i) - (∑ i, p i false) = 1 := by norm_num [p, Fintype.sum_bool]
