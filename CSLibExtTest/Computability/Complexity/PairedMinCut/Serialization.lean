/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.Serialization

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open CSLibExt.Complexity.NPComplete.PairedMinCut
open Serialization

-- The public byte-level contract connects the actual walk to the reduction, including rewards.
example : independentSetToPairedMinCut (encodeKG 1 3 [true, false, true]) =
    delimit (Computability.encodeNat 6) ++
      (delimit (bitEncode (Rewards.rewards 3 3) ++
        (Walk.emitPrefix 3 4 11 3 [true, false, true].reverse 6 []).2) ++
          Computability.encodeNat 10) := by
  have hfound : (pairs 3).filter (fun e => adjBits 3 [true, false, true] e.1 e.2) =
      [(0, 2), (1, 2)] := by decide
  simpa [hfound] using valid_serialization 1 3 [true, false, true] (by decide) (by decide)

example (k n : ℕ) (bits : List Bool) (hlen : bits.length = (pairs n).length) (hk : k ≤ n) :
    let found := (pairs n).filter fun e => adjBits n bits e.1 e.2
    let B := (n + 1) * found.length + (n - k)
    independentSetToPairedMinCut (encodeKG k n bits) =
      delimit (Computability.encodeNat (n + 1 + found.length)) ++
        (delimit (bitEncode (Rewards.rewards n n) ++
          (Walk.emitPrefix n (n + 1) (B + 1) n bits.reverse (n + 1 + found.length) []).2) ++
            Computability.encodeNat B) := valid_serialization k n bits hlen hk
