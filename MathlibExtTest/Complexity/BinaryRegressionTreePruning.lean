/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryRegressionTreePruning
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Statistics Finset
open scoped BigOperators

example : IsLeast {v : ℝ | 0 ≤ v ∧ min (2+v) (v+v) = 2+v} 2 := by
  have res := (binary_regression_tree_pruning (.mul (.of 0) (.of 2))).2.2
  norm_num [FreeMagma.mul_eq,filter_insert,filter_singleton,max'_insert] at res ⊢
  exact res
