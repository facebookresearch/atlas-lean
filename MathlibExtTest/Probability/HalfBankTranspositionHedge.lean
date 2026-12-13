/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HalfBankTranspositionHedge
import Mathlib.Tactic

/-! # Sampling exposure under budgeted pair interchanges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines averaging samplers. The two-slot proposal design with an unknown limited set of transpositions is derived here. -/

namespace HalfBankTranspositionHedgeTest
open MathlibExt.Probability.HalfBankTranspositionHedge

example : bill (fun _ : Bool ↦ 3) (fun _ ↦ 1) (fun _ ↦ 0) {true} = 8 := by
  norm_num [bill,Fintype.sum_bool]

end HalfBankTranspositionHedgeTest
