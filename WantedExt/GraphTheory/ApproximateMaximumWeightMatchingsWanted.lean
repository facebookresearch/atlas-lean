/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matching.EndpointDeletion
public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.GraphTheory.ApproximateMaximumWeightMatchings

@[expose] public section

namespace MathlibExt.Combinatorics.Matching

open scoped NNReal

/-- A `(1 + ε)`-approximate maximum matching: `M` is a matching, `0 < ε < 1`, and
`ν(G) ≤ (1 + ε) |M|`, where `ν(G)` is the maximum matching cardinality; the factor multiplies
the candidate's size, not the optimum. -/
def IsApproximateMaximumMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    (ε : ℝ) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ 0 < ε ∧ ε < 1 ∧
    (matchingNum G : ℝ) ≤ (1 + ε) * (M.edgeSet.ncard : ℝ)

end MathlibExt.Combinatorics.Matching
