/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.Topology.ContinuousMap.CompactDiscrete
import Mathlib.Topology.UnitInterval

/-!
# Compact-open topology on two distinct interval maps

The unit interval is compact and the two-point space is discrete. Hence its continuous-map
space with the compact-open topology is discrete. The two constant maps remain distinct,
as detected at the left endpoint.
-/

namespace MathlibExtTest.CompactDiscrete

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

example : DiscreteTopology C(unitInterval, Bool) :=
  ContinuousMap.discreteTopology_of_compact_domain

example : (ContinuousMap.const unitInterval true : C(unitInterval, Bool)) ≠
    ContinuousMap.const unitInterval false := by
  intro h
  have hbad := congrArg (fun f : C(unitInterval, Bool) => f (0 : unitInterval)) h
  cases hbad

end MathlibExtTest.CompactDiscrete
