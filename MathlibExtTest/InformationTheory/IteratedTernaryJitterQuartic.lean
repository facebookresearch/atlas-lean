/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IteratedTernaryJitterQuartic
import Mathlib.Tactic

/-! # Iterated key jitter on polynomial words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by evaluations. The independent ternary perturbations of real evaluation addresses are introduced here. -/

namespace IteratedTernaryJitterQuarticTest
open MathlibExt.InformationTheory.IteratedTernaryJitterQuartic

example : blur ![0,0,0,0,1] 1 2 (1/3) (1/6) 0 = 3 ∧
    blur ![0,0,0,0,1] 2 3 (1/10) (1/15) 0 = 7 := by norm_num [blur]

end IteratedTernaryJitterQuarticTest
