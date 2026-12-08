/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.BusyBeaver

@[expose] public section

namespace Cslib.BusyBeaverWanted

open Cslib.BusyBeaver

/-- **A block of ones on the blank tape.** For every natural number `x ≥ 1`, there is a
Busy Beaver machine with `x + 1` working states that halts from the blank tape with exactly
`x + 1` consecutive ones and its head on the rightmost one.

Source: T. Radó, "On non-computable functions", Bell System Technical Journal
41(3):877–884 (1962), Section V, the machine `M_x^0` in the proof of the Theorem (p. 881). -/
theorem_wanted exists_block_of_ones_wanted (x : ℕ) (hx : 1 ≤ x) :
    ∃ (M : Machine (x + 1)) (h : Halts M),
      onesAt M (haltTime M h) = x + 1 ∧
      ∀ i : ℤ, (run M (haltTime M h)).tape i = 1 ↔
        i ∈ Set.Icc ((run M (haltTime M h)).head - (x : ℤ))
          (run M (haltTime M h)).head

end Cslib.BusyBeaverWanted
