/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleUsePrefixBiasOption
import Mathlib.Tactic

/-! # A single optional bias in a prefix tree

Source: Salil P. Vadhan, [*Pseudorandomness*](
https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §6.1.1, independent and prefix-dependent bit probabilities, pp.
170–171. Vadhan bounds conditional bit biases and contrasts them with independence. This file
evaluates the gain at one fork; the optimality proof is in the imported module. -/

namespace SingleUsePrefixBiasOptionTest
open MathlibExt.Probability.SingleUsePrefixBiasOption
example : bonus (1/4) (.fork (.leaf 0) (.leaf 1)) = 1/4 := by norm_num [bonus,fair]
end SingleUsePrefixBiasOptionTest
