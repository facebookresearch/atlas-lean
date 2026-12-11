/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianIntervalBoundaries
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := gaussian_interval_boundaries ({0} : Finset ℕ) (fun _ => (0:ℝ)) (fun _ => (1:ℝ))
  (by intros; norm_num) (by simp)
