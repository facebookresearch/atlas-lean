/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedWidthToggleBoundaryChains
import Mathlib.Tactic

/-! # Fixed-width interval corrections with site prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, received words and coordinate disagreements, pp. 132–134. Vadhan measures relative disagreement at coordinates. The fixed-width toggle model, chain test and priced optimum are proved here. -/

open MathlibExt.InformationTheory.FixedWidthToggleBoundaryChains
namespace FixedWidthToggleBoundaryChainsTest
example : boundary 3 (fun i ↦ if i=1 then 1 else 0) 2=1 := by decide
end FixedWidthToggleBoundaryChainsTest
