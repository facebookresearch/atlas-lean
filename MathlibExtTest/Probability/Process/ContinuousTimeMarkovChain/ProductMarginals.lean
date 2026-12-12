/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ProductMarginals
import Mathlib.Tactic.NormNum

/-! # A stationary joint law need not split into a product -/

private def correlated (ij : Bool × Bool) : ℝ := if ij.1 = ij.2 then 1 / 2 else 0

example : (∑ s, correlated s) = 1 ∧
    correlated (true, true) ≠ (∑ j, correlated (true, j)) * ∑ i, correlated (i, true) := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, correlated]
