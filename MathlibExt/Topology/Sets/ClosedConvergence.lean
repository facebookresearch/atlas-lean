/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactness.Compact

/-!
# The topology of closed convergence

`closedConvergenceTopology Y` is the topology of closed convergence on the subsets of a
topological space `Y`, given by its usual subbasis.
-/

@[expose] public section

namespace MathlibExt.Topology

/-- The topology of closed convergence on subsets of a space `Y`, given by its subbasis: the sets
`{F | F ∩ K = ∅}` for compact `K ⊆ Y` and `{F | F ∩ U ≠ ∅}` for open `U ⊆ Y`. On the closed
subsets of a locally compact space this is the usual topology of closed convergence.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, pp. 148–149 (closed convergence in a locally compact
space). -/
def closedConvergenceTopology (Y : Type*) [TopologicalSpace Y] : TopologicalSpace (Set Y) :=
  TopologicalSpace.generateFrom
    ({S | ∃ K : Set Y, IsCompact K ∧ S = {F | Disjoint F K}} ∪
      {S | ∃ U : Set Y, IsOpen U ∧ S = {F | (F ∩ U).Nonempty}})

end MathlibExt.Topology

end
