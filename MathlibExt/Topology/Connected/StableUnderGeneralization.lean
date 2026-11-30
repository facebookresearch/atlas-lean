/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Inseparable

/-!
# Connected components are closed under generalization

* `isClosed_and_stableUnderGeneralization_connectedComponent`: a connected component of a
  topological space is closed and stable under generalization.

If `y` specializes to a point of a connected component, the closure of `y`, which is irreducible
and hence connected, meets that component and so lies in it.

Reference: the Stacks project, Morphisms of Schemes, Definition 29.27.3 (Tag 04PX), which applies
Lemma 29.27.1 (Tag 04PW) to a connected component.
-/

@[expose] public section

/-- **Connected components are closed under generalization.** A connected component of a
topological space is closed and closed under generalization: if `y` specializes to a point of the
connected component of `x`, then `y` lies in it. -/
theorem isClosed_and_stableUnderGeneralization_connectedComponent {X : Type*}
    [TopologicalSpace X] (x : X) :
    IsClosed (connectedComponent x) ∧ StableUnderGeneralization (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent, fun z y hyz hz => ?_⟩
  have hcl : closure {y} ⊆ connectedComponent x := by
    rw [connectedComponent_eq hz]
    exact isPreconnected_singleton.closure.subset_connectedComponent
      (specializes_iff_mem_closure.1 hyz)
  exact hcl (subset_closure rfl)

