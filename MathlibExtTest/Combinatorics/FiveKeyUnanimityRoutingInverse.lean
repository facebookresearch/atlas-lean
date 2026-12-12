/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FiveKeyUnanimityRoutingInverse
import Mathlib.Tactic

/-! # Two-bucket routing from three-key unanimity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random address laws and collisions, pp. 64–67. Vadhan studies random address maps and collisions. The independent two-bucket model and five-key threshold for triple-only identification are proved here. -/

open MathlibExt.Combinatorics.FiveKeyUnanimityRoutingInverse
namespace FiveKeyUnanimityRoutingInverseTest
example : meet 0 0 0=1/4 := by norm_num [meet]
end FiveKeyUnanimityRoutingInverseTest
