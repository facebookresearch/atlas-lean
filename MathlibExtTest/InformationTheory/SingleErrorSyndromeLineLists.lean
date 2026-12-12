/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleErrorSyndromeLineLists
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Single-error lists from check-column lines

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problems 5.4–5.5, pp. 160–162. Vadhan asks about linear codes, their weights and parity checks. The exact finite-field explanation count, including zero columns and the no-error word, is derived here. -/

open MathlibExt.InformationTheory.SingleErrorSyndromeLineLists Finset
namespace SingleErrorSyndromeLineListsTest
-- Over three symbols, two different nonzero scalar columns lie on the same line.
-- Both coordinates can explain syndrome one, but neither can explain zero by a nonzero error.
private def C (i : Bool) : ZMod 3 := if i then 2 else 1
example : (errors (F := ZMod 3) C 1).card=2 ∧ (errors (F := ZMod 3) C 0).card=0 := by
  decide +kernel
end SingleErrorSyndromeLineListsTest
