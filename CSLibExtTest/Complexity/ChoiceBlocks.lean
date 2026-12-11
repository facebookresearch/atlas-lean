/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ChoiceBlocks
meta import CSLibExt.Complexity.ChoiceBlocks

/-! # Data-dependent phase boundaries and a verifier that needs a deterministic suffix -/

open Cslib.Complexity.ChoiceBlocks

private def paths : ℕ → View ℕ
  | 0 => .fork true 1 2
  | 1 => .fork false 3 4
  | 2 => .fork true 1 3
  | 3 => .stop true
  | _ => .stop false

#guard outcome paths true 3 0 == (true,2)
#guard outcome paths false 3 0 == (true,3)
-- The first row uses one bit on the left route but two on the right route.
#guard replay paths 2 3 true 0 (fun _ _ => false) == (true,2)
#guard replay paths 2 3 true 0 (fun i _ => i == 1) == (false,2)
#guard replay paths 2 3 true 0 (fun _ _ => true) == (true,2)
#guard audit paths 2 3 true 0 (fun _ _ => false) == (true,5)
#guard replay paths 2 1 true 0 (fun _ _ => true) == (false,1)

-- Two single-bit rows test equality. A separate deterministic transition is required before
-- halting, and must not introduce an alternation after the last row.
private abbrev S := List Bool × Bool
private def feed (s : S) (b : Bool) : S := (b::s.1,false)
private def verify (s : S) : Bool ⊕ S := if s.2 then
    .inl (match s.1 with | [a,b] => a == b | _ => false) else .inr (s.1,true)
#guard fromVerifier 0 feed verify 2 1 false ([],false) == (true,2)
#guard fromVerifier 0 feed verify 2 1 true ([],false) == (false,2)
#guard fromVerifier 0 feed verify 2 0 false ([],false) == (false,2)
#guard testTable feed verify 1 (fun _ : Fin 2 => fun _ : Fin 1 => false) ([],false)
