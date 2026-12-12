/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AbsorbingClockVarianceLedger
import Mathlib.Tactic

/-! # Local noise contributions to an absorbing walk clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan defines finite-walk hitting times and transitions. The second-moment balance and support-sensitive variance ledger are proved here. -/

open MathlibExt.Probability.AbsorbingClockVarianceLedger
namespace AbsorbingClockVarianceLedgerTest
-- With zero surviving transitions there is no continuation contribution.
example : cont (fun _ _ : Bool ↦ 0) (fun i ↦ if i then 2 else 3) true=0 := by
  simp [cont]
end AbsorbingClockVarianceLedgerTest
