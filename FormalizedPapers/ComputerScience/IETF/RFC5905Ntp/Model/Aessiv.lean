/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `ntp/protocol/nts/aessiv.go` from meta/time (https://github.com/meta/time), commit `d92aa261e0560976eb0452011c710e35799c91d4`, distributed under the Apache License, Version 2.0 by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Spec.Siv

/-!
# Model: facebook/time `ntp/protocol/nts/aessiv` (`cmac.go`, `aessiv.go`)

At the revision named in the credit block above. `E` is `c.bc.Encrypt` (AES under the S2V key),
abstract. In-place loops over a 16-octet block are written as functions: `mulByX`'s
iteration `i` reads `block[i]` and `block[i+1]`, which no earlier iteration wrote.
`subtle.XORBytes` XORs the common prefix of its inputs (`xorB`).
-/

namespace Ntp.Go

open Ntp.Spec (zero16)

/-- `mul`: the doubling constant 0x87. -/
def mulConst : UInt8 := 0x87
/-- `pad`: the padding octet 0x80. -/
def padByte : UInt8 := 0x80

/-- The shift of `mulByX`: `block[i] = block[i]<<1 | block[i+1]>>7`, and the last octet
`block[15]<<1 ^ reduce`. -/
def shiftLoop : List UInt8 → UInt8 → List UInt8
  | [], _ => []
  | [b], r => [(b <<< 1) ^^^ r]
  | b :: c :: rest, r => ((b <<< 1) ||| (c >>> 7)) :: shiftLoop (c :: rest) r

/-- `mulByX`: `reduce = ConstantTimeSelect(block[0] >> 7, mul, 0)`. -/
def mulByX (block : List UInt8) : List UInt8 :=
  shiftLoop block (if (block.headD 0 >>> 7).toNat = 1 then mulConst else 0)

/-- `newCMAC`'s subkeys: `k1 = mulByX(E(0))`, `k2 = mulByX(k1)`. -/
def newCMACKeys (E : List UInt8 → List UInt8) : List UInt8 × List UInt8 :=
  (mulByX (E zero16), mulByX (mulByX (E zero16)))

/-- `compute`'s loop over `M_1 ... M_(n-1)`: `out = data[:16] ^ out`, encrypt in place. -/
def computeLoop (E : List UInt8 → List UInt8) :
    Nat → List UInt8 → List UInt8 → List UInt8 × List UInt8
  | 0, out, data => (out, data)
  | k + 1, out, data => computeLoop E k (E (xorB (data.take 16) out)) (data.drop 16)

/-- The last block of `compute` and `xorEndAndCompute`: a complete block XOR `k1`, or the
octets, `pad`, zeros, XOR `k2`. -/
def lastBlock (k1 k2 data : List UInt8) : List UInt8 :=
  if data.length = 16 then xorB data k1
  else xorB (data ++ [padByte] ++ zeros (15 - data.length)) k2

/-- `compute(out, data)`: AES-CMAC. -/
def compute (E : List UInt8 → List UInt8) (k1 k2 data : List UInt8) : List UInt8 :=
  let nb := if 0 < data.length ∧ data.length % 16 = 0 then data.length / 16 - 1
    else data.length / 16
  let (out, rest) := computeLoop E nb zero16 data
  E (xorB out (lastBlock k1 k2 rest))

/-- `xorEndAndCompute`'s loop: block `i` also folds in the part of `last` that overlaps it
(`(i+1)*16 > startPos`), XORed into the chaining value's final `portionSize` octets. -/
def xorEndLoop (E : List UInt8 → List UInt8) :
    Nat → Nat → Nat → List UInt8 → List UInt8 → List UInt8 →
      List UInt8 × List UInt8 × List UInt8
  | 0, _, _, out, data, last => (out, data, last)
  | k + 1, i, startPos, out, data, last =>
    let out1 := xorB (data.take 16) out
    if startPos < (i + 1) * 16 then
      let p := (i + 1) * 16 - startPos
      xorEndLoop E k (i + 1) startPos
        (E (out1.take (16 - p) ++ xorB (out1.drop (16 - p)) (last.take p))) (data.drop 16)
        (last.drop p)
    else xorEndLoop E k (i + 1) startPos (E out1) (data.drop 16) last

/-- `xorEndAndCompute`'s two errors, in the order Go checks them: "invalid size for last",
then "invalid size for data". -/
inductive CmacError
  | lastSize
  | dataSize
  deriving DecidableEq, Repr

/-- `xorEndAndCompute(out, data, last)`: AES-CMAC of `data xorend last`; it rejects a
`last` that is not one block, then a `data` shorter than one block. -/
def xorEndAndCompute (E : List UInt8 → List UInt8) (k1 k2 data last : List UInt8) :
    Except CmacError (List UInt8) :=
  if last.length ≠ 16 then .error .lastSize
  else if data.length < 16 then .error .dataSize
  else
    let nb := if data.length % 16 = 0 then data.length / 16 - 1 else data.length / 16
    let (out, rest, last') := xorEndLoop E nb 0 (data.length - 16) zero16 data last
    let lb := xorB rest last'
    .ok (E (xorB out (if rest.length = 16 then xorB lb k1
      else xorB (lb ++ [padByte] ++ zeros (15 - lb.length)) k2)))

/-- `s2v` with `d0 = compute(zero block)` cached by `NewAESSIV`; it returns
`xorEndAndCompute`'s error, as Go does. -/
def s2v (E : List UInt8 → List UInt8) (k1 k2 : List UInt8) (msg : List UInt8)
    (components : List (List UInt8)) : Except CmacError (List UInt8) :=
  let block := components.foldl (fun b c => xorB (mulByX b) (compute E k1 k2 c))
    (compute E k1 k2 zero16)
  if 16 ≤ msg.length then xorEndAndCompute E k1 k2 msg block
  else
    let b1 := xorB (mulByX block) msg ++ (mulByX block).drop msg.length
    .ok (compute E k1 k2 (b1.take msg.length ++ [(b1.getD msg.length 0) ^^^ padByte] ++
      b1.drop (msg.length + 1)))

/-- `ctrCrypt`'s counter: the synthetic IV with `counter[8] &= 0x7f`, `counter[12] &= 0x7f`. -/
def ctrCounter (siv : List UInt8) : List UInt8 :=
  (siv.set 8 (siv.getD 8 0 &&& 0x7f)).set 12 (siv.getD 12 0 &&& 0x7f)

end Ntp.Go
