/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryRelativeEntropyThreePoint
import all MathlibExtTest.InformationTheory.BinaryRelativeEntropyOrder

open scoped ENNReal unitInterval
open MathlibExt.InformationTheory MathlibExtTest.InformationTheory.BinaryRelativeEntropyOrder

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropyThreePoint

/-- `ereal_binaryRelativeEntropy_three_point` with $p = 0$, $q = 1/2$ and $\varepsilon = 1/4$,
for the extended-real binary relative entropy. -/
example :
    _root_.InformationTheory.binaryRelativeEntropy 0 quarter ≤
        _root_.InformationTheory.binaryRelativeEntropy 0 half -
          _root_.InformationTheory.binaryRelativeEntropy quarter half ∧
      _root_.InformationTheory.binaryRelativeEntropy 0 half -
          _root_.InformationTheory.binaryRelativeEntropy quarter half ≤
        _root_.InformationTheory.binaryRelativeEntropy 0 half -
          ((2 * (1 / 4 : ℝ) ^ 2 : ℝ) : EReal) := by
  refine ereal_binaryRelativeEntropy_three_point (by norm_num [quarter, half])
    unitInterval.nonneg' quarter_le_half ?_
  rw [(_root_.InformationTheory.binaryRelativeEntropy_spec 0 half).2.2.2.2.1]
  split_ifs with h
  · exact absurd h half_ne_one
  · exact EReal.coe_lt_top _

end MathlibExtTest.InformationTheory.BinaryRelativeEntropyThreePoint
