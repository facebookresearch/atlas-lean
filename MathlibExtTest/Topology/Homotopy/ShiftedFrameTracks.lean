/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ShiftedFrameTracks
import Mathlib.Tactic

noncomputable section
open StableStiefel ContinuousMap

-- The two half-tracks have an identical parametrized seam in the enlarged finite stage.
example {k q : ℕ} (v : bounded k q) : half true (0, v) = half false (1, v) :=
  Subtype.ext (half_shift v).2

end
