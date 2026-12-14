/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.LogisticMapTwoStepError

/-!
# Tests for the two-step error at the positive logistic fixed point

For `r = 3` the fixed point is `2 / 3`, and at `x = 1 / 2` the two-step factor has absolute value
less than one.
-/

namespace MathlibExtTest.Dynamics.LogisticMapTwoStepError

open MetaMathlibExt MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted

example : |(1 - 3 * (1 / 2 : ℝ)) * (1 - 3 * logisticMap 3 (1 / 2))| < 1 :=
  (logisticMap_two_step_error (r := 3) (x := 1 / 2) (by norm_num) le_rfl
    ⟨by norm_num, by norm_num⟩ (by norm_num)).2 (by norm_num) (by norm_num)

end MathlibExtTest.Dynamics.LogisticMapTwoStepError
