/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ChainMarketBalance
import Mathlib.Tactic

open MathlibExt.GameTheory.ChainMarketBalance

example : balanced 2 3 3 (fun j => (3 : ℝ) - j) := by
  refine ⟨by norm_num, by norm_num, ?_⟩; intro i hi; interval_cases i <;> norm_num
