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

`closedConvergenceTopology Y` is a topology of closed convergence on the subsets of a
topological space `Y`, given by the subbasis of the sets missing a compact set and the sets
meeting an open set.
-/

@[expose] public section

namespace MathlibExt.Topology

/-- The topology of closed convergence on subsets of a space `Y`, given by the subbasis of the
sets `{F | F ∩ K = ∅}` for compact `K ⊆ Y` and `{F | F ∩ U ≠ ∅}` for open `U ⊆ Y`. Noguchi and
Zame say that closed convergence of subsets of a locally compact space "has its usual meaning"
and print no definition of it; this subbasis is the definition taken here.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 149 ("Since the latter space is locally compact,
closed convergence has its usual meaning"). -/
@[instance_reducible]
def closedConvergenceTopology (Y : Type*) [TopologicalSpace Y] : TopologicalSpace (Set Y) :=
  TopologicalSpace.generateFrom
    ({S | ∃ K : Set Y, IsCompact K ∧ S = {F | Disjoint F K}} ∪
      {S | ∃ U : Set Y, IsOpen U ∧ S = {F | (F ∩ U).Nonempty}})

end MathlibExt.Topology

end
