/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.OutputDirectory
meta import CSLibExt.Complexity.OutputDirectory

/-! # An interior zero and EOF have different range answers -/
open Cslib.Complexity.OutputDirectory
private def writer : Stream Nat
  | 0 => some (none,1) | 1 => some (some true,2) | 2 => some (none,3)
  | 3 => some (some false,4) | _ => none
private def runQuery {C} (M : C → Bool ⊕ C) : Nat → C → Option Bool
  | 0,_ => none | k+1,c => match M c with | .inl b => some b | .inr d => runQuery M k d
private def probe (range : Bool) (j t : Nat) := runQuery (query writer range j) t (0,Fin.last j)
#guard probe false 0 1 == none
#guard probe false 0 2 == some true
#guard probe false 1 4 == some false
#guard probe true 1 4 == some true
#guard probe true 2 4 == none
#guard probe true 2 5 == some false
#guard probe false 7 5 == some false
private def drive {C} (M : Stream C) : Nat → C → Option (List Bool)
  | 0,_ => none | k+1,c => match M c with
    | none => some []
    | some (v,d) => (drive M k d).map (v.toList++·)
private def init (_ : Bool) (i : Fin 5) : Nat × Fin 5 := (0,i)
private def roundTrip := stream 4 init (fun r _ => query writer r 4)
#guard drive roundTrip 16 (0,true,init true 0) == none
#guard drive roundTrip 17 (0,true,init true 0) == some [true,false]
-- A spurious bit query after EOF would loop, but the driver stops before making it.
private def emptyDriver := stream 0 (fun _ _ => ()) (fun range _ _ => if range then .inl false else .inr ())
#guard drive emptyDriver 1 (0,true,()) == some []
-- Cap `P = 1` and the word `[false]`: the value computation would loop at address `1`. Range
-- at zero, emitting `false`, and the out-of-range reply at the cap take three inspections.
private def capDriver := stream 1 (fun _ _ => ())
  (fun range i _ => if range then .inl (decide (i.val < 1)) else if i.val = 1 then .inr ()
    else .inl false)
#guard drive capDriver 2 (0,true,()) == none
#guard drive capDriver 3 (0,true,()) == some [false]
