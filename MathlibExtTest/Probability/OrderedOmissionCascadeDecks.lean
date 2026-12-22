/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderedOmissionCascadeDecks
import Mathlib.Tactic

/-! # Higher omission effects in ordered affine updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.1, p. 226. Vadhan compares stages of a hybrid argument. Here dropping selected scalar updates gives a higher-order change in the final response. -/

namespace OrderedOmissionCascadeDecksTest
open MathlibExt.Probability.OrderedOmissionCascadeDecks

example : mixed (fun b : Bool ↦ if b then 2 else 3) (fun _ ↦ 1)
    [(true,true),(false,true)] 1 = 4 := by norm_num [mixed]

end OrderedOmissionCascadeDecksTest
