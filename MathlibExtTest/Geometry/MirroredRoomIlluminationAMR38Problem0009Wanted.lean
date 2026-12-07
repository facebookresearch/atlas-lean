/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted

namespace MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted

/-- The statement is proved and available under its name. -/
example : ¬ everyPointIlluminatesEveryPoint := everyPointIlluminatesEveryPoint_refuted

/-- Spelled out: some polygonal room has a floor point that does not illuminate another floor
point of the same room. -/
example : ∃ R : PolygonalRoom, ∃ source ∈ R.inside, ∃ target ∈ R.inside,
    ¬ Illuminates R source target := by
  by_contra h
  push Not at h
  exact everyPointIlluminatesEveryPoint_refuted h

end MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted
