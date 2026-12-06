/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import MathlibExt.GroupTheory.LeftInvariantMean

@[expose] public section

open scoped BigOperators
open BoundedContinuousFunction WithTopology

namespace MathlibExt.GroupTheory.FiniteGroupsLeftInvariantMeanWanted

/-- Every finite group admits a left-invariant mean given by the uniform average of bounded real
functions on its discrete copy. See Clara Löh, *Group Cohomology*, Universität Regensburg,
July 30, 2019, Example 2.1.12. -/
public theorem_wanted exists_leftInvariantMean_eq_average (G : Type*) [Group G] [Fintype G] :
    ∃ m : MetaMathlibExt.LeftInvariantMean G, ∀ f : WithDiscreteTopology G →ᵇ ℝ,
      m.toPositiveLinearMap f = (∑ x : G, f (toTopology _ x)) / (Fintype.card G : ℝ)

end MathlibExt.GroupTheory.FiniteGroupsLeftInvariantMeanWanted
