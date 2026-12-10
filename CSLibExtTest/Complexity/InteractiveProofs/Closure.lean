/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.InteractiveProofs.Closure
import CSLibExt.Complexity.InteractiveProofs.PaddingPolyTime

open Cslib.Complexity.Classes Cslib.Complexity.InteractiveProofs
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

namespace Cslib.Complexity.InteractiveProofs.Tests

-- Reading one coin out of three multiplies the count by `2 ^ 2`.
example : Set.ncard {coins : Fin 3 → Bool | (List.ofFn coins).take 1 = [true]} =
    2 ^ 2 * Set.ncard {coins : Fin 1 → Bool | List.ofFn coins = [true]} :=
  ncard_take_ofFn (fun l => l = [true]) (by norm_num)

-- Once its own round is over, the padded verifier sends the empty message.
example (Vmsg : List Bool × List Bool × List (List Bool) → List Bool) :
    padMsg Vmsg (fun _ => 1) (fun _ => 0) ([], [true], [[true], []]) = [] :=
  padMsg_of_le (by simp)

-- Inside its own round it truncates the coins.
example (Vmsg : List Bool × List Bool × List (List Bool) → List Bool) :
    padMsg Vmsg (fun _ => 1) (fun _ => 1) ([], [true, false], []) = Vmsg ([], [true], []) :=
  padMsg_of_lt (by simp)

-- The padded decision rejects a transcript entry above the cap.
example (Vdec : List Bool × List Bool × List (List Bool) → Bool) :
    padDec Vdec (fun _ => 1) (fun _ => 0) (fun _ => 0) ([], [], [[true], []]) = false := by
  simp [padDec]

-- The padded prover answers the extra rounds with empty replies.
example (P : List (List Bool) → List Bool) : padProver P 1 [[], [], []] = [] := by
  simp [padProver]

-- The frame walk keeps the first two entries and checks them against a cap of one.
example : ipFrames [true, true] [true] (bitEncode [[true], [], [false, true]]) =
    ([[true], []], true) := by
  rw [ipFrames_encode]
  rfl

example : ipFrames [true, true, true] [true] (bitEncode [[true], [], [false, true]]) =
    ([[true], [], [false, true]], false) := by
  rw [ipFrames_encode]
  rfl

-- A length-changing reduction: `L` on the self-delimited form of the input.
example {L : List Bool → Bool} (h : L ∈ IP) : (fun x => L (delimit x)) ∈ IP :=
  mem_IP_of_polyManyOneRed ⟨delimit, polyDelimit, fun _ => rfl⟩ h

end Cslib.Complexity.InteractiveProofs.Tests
