/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OrderedProbeDisplacementLayouts
import Mathlib.Tactic

/-! # Optimal forward-probe displacement layouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary example, pp. 66–67. Vadhan discusses collision-free static lookup. This deterministic placement problem fixes the occupied slots and disallows backward movement; it makes no claim about online insertion dynamics. -/

open MathlibExt.Combinatorics.OrderedProbeDisplacementLayouts Finset
namespace OrderedProbeDisplacementLayoutsTest
-- Homes zero and one can use slots one and two in either order. The two squared
-- displacements sum to two in sorted order, four in reverse; the total distance stays two.
private def slot (i : Bool) : ℝ := if i then 2 else 1
private def home (i : Bool) : ℝ := if i then 1 else 0
example : (slot false-home false)^2+(slot true-home true)^2=2 ∧
    (slot false-home true)^2+(slot true-home false)^2=4 := by norm_num [slot,home]
end OrderedProbeDisplacementLayoutsTest
