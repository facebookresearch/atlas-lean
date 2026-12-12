/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Crypto.Protocols.ParityCoin

open Cslib.Crypto.ParityCoin MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin

private def bit (b : Bool) : Fin 1 → Bool := fun _ ↦ b
private def toyPerm (x : Fin 1 → Bool) : Fin 1 → Bool := fun i ↦ !x i

#guard finish toyPerm (bit false, bit true) false (some (bit true)) = some true
#guard finish toyPerm (bit false, bit true) true (some (bit true)) = some false
#guard finish toyPerm (bit false, bit true) true (some (bit false)) = none
#guard finish toyPerm (bit false, bit true) true none = none

-- For one-bit inputs the constant-false receiver yields zero on three out of four pairs.
private def outcomes (C : List GLGate) := [false, true].flatMap fun x ↦ [false, true].map fun r ↦
  ((glCircuitEval C (List.ofFn (glPair (toyPerm (bit x)) (bit r)))).getLast?).bind fun b ↦
    finish toyPerm (toyPerm (bit x), bit r) b (some (bit x))

#guard outcomes [(1, [0])] = [some false, some false, some false, some true]
#guard outcomes [(1, [0]), (2, [0])] = [some true, some true, some true, some false]
#guard outcomes [] = [none, none, none, none]

example (t : Bool) : ∃ D : List GLGate, D.length ≤ 2 ∧
    forceProb toyPerm [(1, [0])] t = predictSucc D toyPerm :=
  receiver_predictor toyPerm [(1, [0])] t
