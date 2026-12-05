/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Bytes

/-!
# RFC 8878 §4.2.1: Huffman tree descriptions

From the decoded weights to the prefix-code lengths (§4.2.1, §4.2.1.3):

* the explicit weights cover literal values `0 .. n - 1`; the last present literal's weight is
  implied by "completing to the nearest power of 2", which "gives Max_Number_of_Bits the depth
  of the current tree". This specification reads "depth" strictly: some code has length
  `Max_Number_of_Bits`, i.e. some weight is 1. That is an interpretive strengthening the text
  does not state as a separate rule; the reference decoder applies it;
* `Number_of_Bits = Max_Number_of_Bits + 1 - Weight` for a non-zero weight, 0 otherwise;
* "This specification limits the maximum code length to 11 bits";
* §4.2.1.2: at most 255 weights are decoded ("its maximum possible decompressed size, which is
  255, since literal values span from 0 to 255, and the last symbol's Weight is not
  represented").
-/

namespace Rfc8878Zstd.Spec

/-- §4.2.1: the maximum code length. -/
def huffmanMaxBits : Nat := 11

/-- `2^(Weight-1)` for a non-zero weight, 0 for weight 0. -/
def weightValue (w : Nat) : Nat := if w = 0 then 0 else 2 ^ (w - 1)

/-- The sum of `2^(Weight-1)` over the weights. -/
def weightTotal (ws : List Nat) : Nat := (ws.map weightValue).foldr (· + ·) 0

/-- §4.2.1, §4.2.1.3: from the explicit weights to `Max_Number_of_Bits` and the code length of
every symbol, the implied last one included.

* the total of the explicit weights is completed to the next power of two, `2^Max`;
* the remainder must itself be a power of two (the last weight is an integer);
* the tree's depth must be `Max_Number_of_Bits`, i.e. some symbol has `Weight = 1`;
* `Max_Number_of_Bits ≤ 11`. -/
def weightsToBits (ws : List Nat) : Option (Nat × List Nat) :=
  if 255 < ws.length then none
  else
    let total := weightTotal ws
    if total = 0 then none
    else
      let maxBits := bitLength total
      let rest := 2 ^ maxBits - total
      if 2 ^ Nat.log2 rest ≠ rest then none
      else
        let lastWeight := Nat.log2 rest + 1
        let all := ws ++ [lastWeight]
        if ¬ (1 ∈ all) then none
        else if huffmanMaxBits < maxBits then none
        else some (maxBits, all.map (fun w => if w = 0 then 0 else maxBits + 1 - w))

/-- The Kraft sum of code lengths at depth `m`: `Σ 2^(m - b)` over the non-zero lengths. -/
def kraft (m : Nat) (bitsList : List Nat) : Nat :=
  (bitsList.map (fun b => if b = 0 then 0 else 2 ^ (m - b))).foldr (· + ·) 0

end Rfc8878Zstd.Spec
