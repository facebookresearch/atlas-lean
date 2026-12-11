/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.Configurations
import MathlibExt.Combinatorics.FourColor.Reducibility.Api

/-! # Kernel evaluation of the reducibility check

The reducibility check runs in the kernel with `decide +kernel`. These tests run it on the first
configuration, both in one piece and split into checkpoint segments, check that it rejects a
contract that is not C-reducible, and derive reducibility from it through the soundness theorems. -/

namespace MetaMathlibExt.FourColor

set_option Elab.async false

/-- Configuration 15 with the contract reference `[1]` in place of its own: the contract is
not C-reducible, so the check fails. -/
def cf015Bad : Config := { cf015 with contractRef := [1] }

example : cprsize cf001.prog = 6 := by decide +kernel

example : checkConfig 300 cf001 = true := by decide +kernel

example : checkConfig 300 cf015Bad = false := by decide +kernel

example : cfreducible cf001 :=
  cfreducible_of_check (fuel := 300) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The packed state of the first configuration after one Kempe round. -/
def cf001Round1 : ℕ := checkRounds cf001 1 (checkStartSet cf001)

example : checkFrom 300 cf001 cf001Round1 = true := by decide +kernel

example : cfreducible cf001 :=
  have h6 : 6 ≤ cprsize cf001.prog := by decide +kernel
  have h14 : cprsize cf001.prog ≤ 14 := by decide +kernel
  cfreducible_of_fin h6 h14 (checkInv_step h6 h14 (checkInv_start h6 h14) rfl)
    (by decide +kernel : checkFrom 300 cf001 cf001Round1 = true)

end MetaMathlibExt.FourColor
