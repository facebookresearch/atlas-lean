/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Connected.StableUnderGeneralization

/-!
# Tests for connected components closed under generalization
-/

@[expose] public section

namespace MathlibExtTest.Topology.Connected.StableUnderGeneralization

/-- A point specializing to a point of a connected component lies in that component. -/
example {X : Type*} [TopologicalSpace X] (x y z : X) (hz : z ∈ connectedComponent x)
    (hyz : y ⤳ z) : y ∈ connectedComponent x :=
  (isClosed_and_stableUnderGeneralization_connectedComponent x).2 hyz hz

end MathlibExtTest.Topology.Connected.StableUnderGeneralization
