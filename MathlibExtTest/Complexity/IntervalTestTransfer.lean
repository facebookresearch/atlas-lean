/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntervalTestTransfer
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory in
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :=
  (interval_test_transfer μ μ 0 (by simp)).2 0 0 (by norm_num)
