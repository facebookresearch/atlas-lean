/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PigouBound
import Mathlib.Tactic.NormNum

/-!
# Regressions for the Pigou bound

For unit demand and identity latency, splitting the flow in half gives ratio `4/3`.
An algebraic split beyond the demand checks that the difference is signed, and a
zero-demand comparison tests the convention at zero cost.
-/

open scoped NNReal ENNReal
open MathlibExt.GameTheory.Pigou

namespace PigouBoundTests

private def linear : Latency :=
  ⟨id, monotone_id, continuous_id⟩

private theorem half_split_cost : splitCost linear 1 (1 / 2) = 3 / 4 := by
  norm_num [splitCost, linear, NNReal.coe_div]

private theorem linear_equilibrium_cost : equilibriumCost linear 1 = 1 := by
  norm_num [equilibriumCost, linear]

private theorem linear_half_ratio : ratio linear 1 (1 / 2) = ENNReal.ofReal (4 / 3) := by
  rw [ratio, linear_equilibrium_cost, half_split_cost]
  norm_num

example : ENNReal.ofReal (4 / 3) ≤ bound ({linear} : Set Latency) := by
  rw [← linear_half_ratio]
  exact ratio_le_bound (⟨linear, rfl⟩ : ({linear} : Set Latency)) 1 (1 / 2)

example : splitCost linear 1 2 = 3 := by
  norm_num [splitCost, linear]

example : ratio linear 0 0 = 1 := ratio_self linear 0

example : ratio linear 0 1 = 0 := by
  norm_num [ratio, equilibriumCost, splitCost, linear]

example : bound (∅ : Set Latency) = 0 := by
  simp [bound]

end PigouBoundTests
