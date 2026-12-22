/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderedCutStraddleFibers
import Mathlib.Tactic

/-! # Ordered cut information from independent pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent draws, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan uses independent samples and finite source masses. The straddling test and exact location of the branch ambiguity are proved here. -/

open MathlibExt.Probability.OrderedCutStraddleFibers
namespace OrderedCutStraddleFibersTest
example : cross (1/4)=cross (3/4) := by norm_num [cross]
end OrderedCutStraddleFibersTest
