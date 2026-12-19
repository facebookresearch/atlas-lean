/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SurvivorBankHammingCenter
import Mathlib.Tactic

/-! # Simultaneously robust bankwise midpoint choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures the fraction of coordinate disagreements. This allocation is over banks with prescribed disagreement counts and whole-bank erasures. -/

namespace SurvivorBankHammingCenterTest
open MathlibExt.InformationTheory.SurvivorBankHammingCenter

example : fits (fun _ : Bool ↦ 3) (fun i ↦ if i then -1 else 3) := by
  intro i; cases i <;> norm_num

end SurvivorBankHammingCenterTest
