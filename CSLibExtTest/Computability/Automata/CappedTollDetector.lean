/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.CappedTollDetector
import Mathlib.Data.Fin.VecNotation

/-! # All table entries and the saturation boundary -/

namespace CSLibExtTest.CappedTollDetector

open CappedToll

-- The three columns correspond to a five-, ten-, and twenty-five-cent payment.
example : ∀ q : Fin 6, toll.step q 0 = ![1,2,3,4,5,5] q ∧
    toll.step q 1 = ![2,3,4,5,5,5] q ∧ toll.step q 2 = 5 := by decide

-- Two dimes are insufficient. One more dime overshoots, with the absorbing state keeping
-- the same answer after another payment.
example : toll.eval [1,1] = 4 ∧ toll.eval [1,1,1] = 5 ∧ toll.eval [1,1,1,0] = 5 := by decide

-- The general controller covers both zero-cost letters and an initially paid zero toll.
example (w : List Bool) : w ∈ (controller 0 (fun _ : Bool => 0)).accepts :=
  ((credit_spec 0 _).2 w).mpr (Nat.zero_le _)

end CSLibExtTest.CappedTollDetector
