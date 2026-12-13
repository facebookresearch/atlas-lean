/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.CospanWindingShift
import Mathlib.Tactic

noncomputable section

open CospanTracks TopCat ContinuousMap CategoryTheory
local notation "m" => (TopCat.const (0 : UnitAddCircle) : TopCat.of PUnit ⟶ TopCat.of UnitAddCircle)

-- Even the transport on components records the sign of the selected track.
example (z : homotopyPullback m m) :
    ¬Joined (transport (circleTrack 1) (Homotopy.refl (m).hom) z)
      (transport (circleTrack (-1)) (Homotopy.refl (m).hom) z) := by
  intro h; have w := (joined_iff _ _).mp h; rw [translate, translate] at w; omega

end
