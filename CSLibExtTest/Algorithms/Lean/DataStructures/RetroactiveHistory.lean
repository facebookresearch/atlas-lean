/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.DataStructures.RetroactiveHistory

namespace Cslib.Algorithms.Lean.RetroactiveHistoryTest

open RetroactiveHistory

private inductive Update where
  | push (value : Nat)
  | pop

private abbrev History := Std.TreeMap Nat Update

private def step : List Nat → Update → Option (List Nat)
  | s, .push n => some (n :: s)
  | [], .pop => none
  | _ :: s, .pop => some s

private def insert (h : History) (t : Nat) (op : Update) : Option History :=
  (run (full := false) ([] : List Nat) step h (.insert t op)).map Prod.fst

private def erase (h : History) (t : Nat) : Option History :=
  (run (full := false) ([] : List Nat) step h (.erase t)).map Prod.fst

private def present (h : History) : Option (List Nat) :=
  (run (full := false) ([] : List Nat) step h (.query id)).map Prod.snd

private def atTime (h : History) (t : Nat) : Option (List Nat) :=
  (run (full := true) ([] : List Nat) step h (.queryAt t id)).map Prod.snd

-- Insert out of timestamp order. The pop at 30 now removes 9, not 7, and the state at 20
-- includes the newly inserted operation. Times before the first update retain the initial state.
private def cascade : Option (List Nat × List Nat × List Nat × List Nat) := do
  let h ← insert ∅ 10 (.push 7)
  let h ← insert h 30 .pop
  let before ← present h
  let h ← insert h 20 (.push 9)
  return (before, ← atTime h 9, ← atTime h 20, ← present h)

example : cascade = some ([], [], [9, 7], [7]) := by decide

-- Removing the earlier push would leave a later pop illegal, even though time 10 exists.
private def invalidDeletion : Option History := do
  let h ← insert ∅ 10 (.push 7)
  let h ← insert h 30 .pop
  erase h 10

example : invalidDeletion.isNone = true := by decide

-- Successful deletion also replays the entire suffix rather than restoring a saved version.
private def validDeletion : Option (List Nat) := do
  let h ← insert ∅ 10 (.push 7)
  let h ← insert h 20 (.push 9)
  let h ← insert h 30 .pop
  let h ← erase h 20
  present h

example : validDeletion = some [] := by decide
example : ((insert ∅ 10 (.push 7)) >>= fun h ↦ insert h 10 (.push 9)).isNone = true := by decide
example : (erase ∅ 10).isNone = true := by decide
example : (insert ∅ 10 .pop).isNone = true := by decide

-- An invalid suffix does not poison an earlier prefix query. Deleting the offending event
-- repairs the history; inserting an earlier push can repair it too.
private def illegal : History := (∅ : History).insert 20 .pop

example : present illegal = none := by decide
example : atTime illegal 19 = some [] := by decide
example : atTime illegal 20 = none := by decide
example : (erase illegal 20 >>= present) = some [] := by decide
example : (insert illegal 10 (.push 7) >>= present) = some [] := by decide

-- A historical query belongs only to the full interface, even when its return type agrees.
example : True := by
  fail_if_success
    have _ : Request Nat Update (List Nat) false (List Nat) := Request.queryAt 10 id
  trivial

end Cslib.Algorithms.Lean.RetroactiveHistoryTest
