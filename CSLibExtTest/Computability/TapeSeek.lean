/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.TapeSeek
meta import CSLibExt.Computability.TapeSeek

/-! # Carries across several zero digits move the data head once, not once per borrow -/
open Cslib.Computability.TapeSeek
private def doneAt (w : List Bool) (p t : Nat) := match run t (start w p) with
  | some (.halt,_,q) => some q | _ => none
#guard doneAt [] 8 2 == some 8
#guard doneAt [false,false,false] 8 8 == some 8
#guard doneAt [true] 8 6 == some 9
#guard doneAt [false,false,true] 8 22 == some 12
#guard doneAt [false,false,true] 8 21 == none
#guard doneAt [false,false,true] 8 23 == none
#guard doneAt [true,true,true] 0 30 == some 7
#guard run 1 (start [false,true] 9) == some (.borrow,.digit [true] true [],9)
#guard run 2 (start [false,true] 9) == some (.rewind,.digit [] true [false],10)
#guard run 3 (start [false,true] 9) == some (.rewind,.leftEnd [true,false],10)
-- Terminal configurations: a nonzero address `1` padded with two high zeros halts after
-- `4*1+2*3+2-2*1 = 10` transitions at `p+1`, on a cleared width-three row with the head on the
-- low bit; the all-zero row of width two halts after `6` transitions at `p`.
#guard run 10 (start [true,false,false] 5) == some (.halt,.digit [] false [false,false],6)
#guard run 11 (start [true,false,false] 5) == none
#guard run 6 (start [false,false] 5) == some (.halt,.digit [] false [false],5)
#guard run 7 (start [false,false] 5) == none
