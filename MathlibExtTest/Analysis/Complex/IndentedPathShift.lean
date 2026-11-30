/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.IndentedPathShift

/-! Tests for `MathlibExt.Analysis.Complex.IndentedPathShift`. -/

namespace IndentedPathShiftTest

#check @RectilinearRectangle.indentedPathIntegral
#check @RectilinearRectangle.integral_vertical_eq_indentedPathIntegral_add_boundaryIntegral

end IndentedPathShiftTest
