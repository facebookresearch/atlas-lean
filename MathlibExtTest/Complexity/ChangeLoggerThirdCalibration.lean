/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ChangeLoggerThirdCalibration
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate four independent binary state tickets (the special case
-- of complementary transition chances), then actual noisy log tickets.
example :
    let hits := fun (p den alarm : ℕ) (mask : Fin 8) => ∑ w : Fin 16,
      let states := ∏ i : Fin 4,(if w.val.testBit i.val then p else den-p)
      let logs := ∏ i : Fin 3,(if mask.val.testBit i.val then
        (if w.val.testBit i.val != w.val.testBit (i.val+1) then alarm+50 else alarm) else 100)
      states*logs
    let same := fun i => hits 1 5 20 i*10^4=hits 1 10 27 i*5^4
    same 1 ∧ same 3 ∧ same 5 ∧ ¬same 7 := by decide
