/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.CombinatorialAuctionSubmodularity
import Mathlib.Tactic.NormNum

/-! The valuation hierarchy supplies an actual premise of the submodular coverage API. -/

namespace Cslib.Algorithms.Lean.Submodularity

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

-- The empty ground set still admits a support for its sole normalized valuation.
example : IsXOS (fun _ : Finset Empty => (0 : ℝ)) := by
  apply isXOS_of_union_inter_le <;> simp [Monotone]

-- Two independent items gain their singleton weights even after the first is acquired.
example : MaxNTimesCoverage.IsSubmodular
    (fun S : Finset Bool => ∑ j ∈ S, if j then (7 : ℝ) else 2) := by
  apply isSubmodular_of_grossSubstitutes (isGrossSubstitutes_sum _)
  intro S T hST
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ => by cases j <;> norm_num

end Cslib.Algorithms.Lean.Submodularity
