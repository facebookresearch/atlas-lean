/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Open partial homeomorphisms and punctured neighbourhoods

An open partial homeomorphism `e : OpenPartialHomeomorph α β` sends the punctured neighbourhoods
of a point `x` of its source to punctured neighbourhoods of `e x`
(`OpenPartialHomeomorph.tendsto_nhdsNE`): it is continuous at `x` and injective near `x`.

## Main declarations

* `OpenPartialHomeomorph.tendsto_nhdsNE`.

## References

* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Topology

/-- An open partial homeomorphism `e` sends punctured neighbourhoods of a point `x` of its source to
punctured neighbourhoods of `e x`. -/
theorem OpenPartialHomeomorph.tendsto_nhdsNE {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : OpenPartialHomeomorph α β) {x : α} (hx : x ∈ e.source) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((e.continuousAt hx).mono_left nhdsWithin_le_nhds) (e.eventually_ne_nhdsWithin hx)
