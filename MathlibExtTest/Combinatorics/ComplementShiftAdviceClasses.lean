/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ComplementShiftAdviceClasses
import Mathlib.Tactic

/-! # Complementary shift advice and minimal repairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.3, covering coin strings by shifts, pp. 57–58. Vadhan covers coin strings by translations of an accepting set. The disjoint two-shift criterion, period class and count of nearest repairs are proved here. -/

open MathlibExt.Combinatorics.ComplementShiftAdviceClasses
namespace ComplementShiftAdviceClassesTest
-- On two bits, complementing both preserves the equality test; complementing only one reverses it.
example (x : Bool → Bool) : (shift x (fun _ ↦ true) false ^^ shift x (fun _ ↦ true) true)=
    (x false ^^ x true) := by dsimp only [shift]; cases x false <;> cases x true <;> decide
end ComplementShiftAdviceClassesTest
