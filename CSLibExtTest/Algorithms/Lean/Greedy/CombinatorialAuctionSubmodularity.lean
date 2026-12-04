/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.CombinatorialAuctionSubmodularity
import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchy
import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionSeparations
import Mathlib.Tactic.NormNum

namespace Cslib.Algorithms.Lean.Submodularity

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

-- The empty ground set still admits a support for its sole normalized valuation.
example : IsXOS (fun _ : Finset Empty => (0 : ℝ)) := by
  apply isXOS_of_union_inter_le <;> simp [Monotone]

-- Capping the weights (2, 2, 4) at 4 gives an XOS valuation even though it is not GS.
example : IsXOS submodularNotGS ∧ ¬ IsGrossSubstitutes submodularNotGS :=
  ⟨isXOS_of_union_inter_le submodularNotGS_empty (fun _ _ h => submodularNotGS_mono h)
     submodularNotGS_submodular, submodularNotGS_not_isGrossSubstitutes⟩

-- The GS diminishing-marginals theorem supplies the coverage predicate directly; this
-- implication is due to Gul and Stacchetti, J. Econ. Theory 87 (1999), 95–124.
example : MaxNTimesCoverage.IsSubmodular
    (fun S : Finset Bool => ∑ j ∈ S, if j then (7 : ℝ) else 2) := by
  have hm : Monotone (fun S : Finset Bool => ∑ j ∈ S, if j then (7 : ℝ) else 2) := by
    intro S T hST
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ => by cases j <;> norm_num
  exact fun _ _ _ hST hj => (isGrossSubstitutes_sum _).diminishing_marginal hm hST hj

end Cslib.Algorithms.Lean.Submodularity
