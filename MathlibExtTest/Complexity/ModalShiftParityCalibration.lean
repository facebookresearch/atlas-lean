/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ModalShiftParityCalibration
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count parity agreements over all eight sign words and the actual lag
-- draws (one shared draw versus two independent ones). A three-site
-- law with lag tickets 1,2,2 has a blind probe at zero, but not at one.
example :
    let p : Fin 3 → ℕ := ![1,2,2]
    let num := fun (l k j : Fin 3) => ∑ word : Fin 8,
      let bit := fun (t : Fin 3) => word.val.testBit t.val
      if xor (bit 0) (bit 1)=xor (bit (l-k)) (bit (1+l-j)) then 1 else (0:ℕ)
    let one := fun l => ∑ k,5*p k*num l k k
    let two := fun l => ∑ k,∑ j,p k*p j*num l k j
    one 0=two 0 ∧ one 1>two 1 := by decide
