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
