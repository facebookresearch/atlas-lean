/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AxisRectangle.Region
import Mathlib.Tactic.NormNum

/-! Product volume agrees with area even for a collapsed rectangle. -/

namespace AxisRectangle.TestsRegion
open AxisRectangle

example : MeasureTheory.volume.real (region (((1,1),(2,5)) : Frame ℝ)) = 0 := by
  rw [volume_region (by norm_num [Ordered])]; norm_num [area]

end AxisRectangle.TestsRegion
