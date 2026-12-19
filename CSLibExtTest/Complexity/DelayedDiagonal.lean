/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DelayedDiagonal
meta import CSLibExt.Complexity.DelayedDiagonal

/-! # Shifted inputs and both sides of the first endpoint -/

open Cslib.Complexity.DelayedDiagonal
private def alternate : Machine (Bool ⊕ Bool) := ⟨fun n => .inl (n % 2 == 0),fun
  | .inl b => .inr (.inr false,.inr b)
  | .inr b => .inl b⟩
private def loopM : Machine Unit := ⟨fun _ => (),fun _ => .inr ((),())⟩
-- A root whose left child rejects and whose right child accepts.
private def forkM : Machine (Option Bool) := ⟨fun _ => none,fun
  | none => .inr (some false,some true)
  | some b => .inl b⟩
-- An accepting halt at depth `D` on the left spine; every right child rejects at once.
private def depthM (D : ℕ) : Machine ℕ := ⟨fun _ => 0,fun k =>
  if k = D then .inl true else if D < k then .inl false else .inr (k+1,D+1)⟩
#guard boundary 0 == 2
#guard boundary 1 == 512
#guard branch (fun _ => alternate) 2 [] == (false,0)
#guard branch (fun _ => alternate) 3 [true] == (true,2)
#guard branch (fun _ => alternate) 3 [false] == (false,2)
#guard branch (fun _ => alternate) 4 [true] == (false,2)
-- Endpoint 512 complements the *exhaustive* answer at length 3, not a chosen branch at 513.
#guard branch (fun _ => alternate) 512 [false] == (true,3)
#guard branch (fun _ => loopM) 3 [] == (true,17)
#guard branch (fun _ => loopM) 512 [] == (true,1023)
-- An accepting endpoint sweep: with the choice `[false]` the unchosen right child is still
-- inspected, so the sweep at length 3 accepts and endpoint 512 rejects after 3 inspections.
#guard branch (fun _ => forkM) 512 [false] == (false,3)
-- The endpoint sweep at length 3 has fuel 9: a halt at depth 9 is seen, one at depth 10 is not.
#guard branch (fun _ => depthM 9) 512 [] == (false,19)
#guard branch (fun _ => depthM 10) 512 [] == (true,19)
