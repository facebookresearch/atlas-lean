/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.ClosedSubsetDescent

/-!
# Tests for closed subsets descending along a surjection locally
-/

@[expose] public section

namespace MathlibExtTest.Topology.ClosedSubsetDescent

open TopologicalSpace

/-- The glued subset has the prescribed inverse image. -/
example {X Y : Type} [TopologicalSpace X] {p : Y → X} (hp : Function.Surjective p) {ι : Type}
    {U : ι → Opens X} (hU : IsOpenCover U) {S : Set Y} {T : ι → Set X} (hTU : ∀ i, T i ⊆ U i)
    (hTc : ∀ i, IsClosed ((↑) ⁻¹' T i : Set (U i))) (hTp : ∀ i, p ⁻¹' T i = S ∩ p ⁻¹' U i) :
    p ⁻¹' (⋃ i, T i) = S :=
  (isClosed_iUnion_and_preimage_iUnion_eq_of_surjective hp hU hTU hTc hTp).2

end MathlibExtTest.Topology.ClosedSubsetDescent
