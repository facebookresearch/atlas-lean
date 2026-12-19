/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.AlternatingStack
meta import CSLibExt.Complexity.AlternatingStack

/-! # Branch-dependent polarity, stored right siblings and live deadlines -/
open Cslib.Complexity.AlternatingStack
private def forks : Machine 4 where
  start := 0
  fetch q input bit := if q = 0 then .inr (true,fun b =>
      (if b then 2 else 1,b,if b then some true else none,none))
    else if q = 1 then .inr (false,fun b => (3,b,none,none))
    else if q = 2 then if bit then .inr (input == some true,fun b => (3,b,none,none))
                       else .inl false
    else .inl (bit && input == some true)
private def answer {q n w} (s : State q n w) : Option Bool := match s.1 with
  | .inl b => if s.2.isEmpty then some b else none | .inr _ => none
#guard (afterTicks forks #v[false,true] 2 1).2.length > 0
#guard answer (afterTicks forks #v[false,true] 2 4) == none
#guard answer (afterTicks forks #v[false,true] 2 10) == some true
#guard answer (afterTicks forks #v[false,false] 2 10) == some false
#guard answer (afterTicks forks #v[true,false] 2 20) == some false
#guard answer (afterTicks forks #v[false,true] 1 5) == some false
#guard answer (afterTicks forks #v[false,true] 0 1) == some false
#guard bitCost (afterTicks forks #v[false,true] 2 10) == 2
private def halt : Machine 1 := ⟨0,fun _ i _ => .inl (i == some true)⟩
#guard answer (afterTicks halt #v[true] 0 1) == some true
#guard answer (afterTicks halt #v[] 0 1) == some false
