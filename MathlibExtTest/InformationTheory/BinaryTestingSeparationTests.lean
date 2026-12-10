/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryTestingSeparation

public section

open MathlibExt.InformationTheory

-- The first experiment never errs and the second always errs on this event.
-- The comparison remains valid at the support mismatch (the right hand side is infinite).
example : binaryRelativeEntropy ⟨1/4, by constructor <;> norm_num⟩
    (unitInterval.symm ⟨1/4, by constructor <;> norm_num⟩) ≤ binaryRelativeEntropy 0 1 := by
  apply binaryRelativeEntropy_le_of_separated
  · norm_num
  · norm_num
  · exact bot_le
  · exact le_top
