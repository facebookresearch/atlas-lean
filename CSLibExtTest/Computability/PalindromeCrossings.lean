/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.PalindromeCrossings
meta import CSLibExt.Computability.PalindromeCrossings

/-! # Crossing labels distinguish equal input pairs while ignoring time spent on either side -/
open Cslib.Computability.PalindromeCrossings
private def equalPair : Machine (Option Bool) (Option Bool)
  | none,some b => .inr (some b,none,some true)
  | some b,some c => .inl (b == c)
  | _,_ => .inl false
private def test {Q A} (M : Machine Q A) : Nat → Q → Int → (Int → A) →
    Option (Bool × List (Option Int × Q))
  | 0,_,_,_ => none
  | t+1,q,p,a => match M q (a p) with
    | .inl b => some (b,[])
    | .inr (v,b,d) => (test M t v (motion p d).1 (Function.update a p b)).map
        (fun (yes,l) => (yes,((motion p d).2,v)::l))
private def check (w : List Bool) := test equalPair 3 none 0 (load none some w)
#guard check [true,true] == some (true,[(some 1,some true)])
#guard check [false,false] == some (true,[(some 1,some false)])
#guard check [true,false] == some (false,[(some 1,some true)])
#guard check [false,true] == some (false,[(some 1,some false)])
#guard check [] == some (false,[])
#guard load none some [true] (-1) == none && load none some [true] 1 == none
#guard motion (-2) (some true) == (-1,some (-1))
#guard motion 4 (some false) == (3,some 4)
#guard motion 4 none == (4,none)
private def traceA : List (Option Int × Bool) := [(none,false),(some 1,true),(some 2,false),(some 1,false)]
private def traceB : List (Option Int × Bool) := [(some 1,true),(none,true),(some 1,false)]
#guard crossing 1 traceA == crossing 1 traceB && crossing 1 traceB == [true,false]
#guard crossing 2 traceA != crossing 2 traceB
example : Accept equalPair none 0 (load none some [true,true]) [(some 1,some true)] :=
  .next (v := some true) (b := none) (d := some true) rfl (.stop (by decide))

-- The left-hand input crosses immediately; the other input spends an extra step there.
-- Reusing the right half of the slower run does not require aligning their clocks.
private def waitOne : Machine Nat (Option Bool)
  | 0,some true => .inr (2,none,some true)
  | 0,_ => .inr (1,none,none)
  | 1,_ => .inr (2,none,some true)
  | _,b => .inl (b == some true)
private def fastTape := load none some [true,true,false]
private def slowTape := load none some [false,true,true]
private theorem fast : Accept waitOne 0 0 fastTape [(some 1,2)] :=
  .next (v := 2) (b := none) (d := some true) rfl (.stop (by decide))
private theorem slow : Accept waitOne 0 0 slowTape [(none,1),(some 1,2)] :=
  .next (v := 1) (b := none) (d := none) rfl
    (.next (v := 2) (b := none) (d := some true) rfl (.stop (by decide)))
example : ∃ l, Accept waitOne 0 0 (fun j => if j < 1 then fastTape j else slowTape j) l :=
  splice waitOne 1 fast slow (by decide) (by decide) rfl
#guard test waitOne 2 0 0 fastTape == some (true,[(some 1,2)])
#guard test waitOne 2 0 0 slowTape == none
#guard test waitOne 3 0 0 slowTape == some (true,[(none,1),(some 1,2)])
