/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Basic

/-!
# CMAC (RFC 4493) and S2V (RFC 5297), over an abstract block cipher

Blocks are 128-bit strings, here 16 octets. `E` is the block cipher under a fixed key,
left abstract: the theorems hold for every function from blocks to blocks, so they state
the structure of CMAC, not cryptographic strength. RFC 4493 is the AES-128 instance;
RFC 5297's AES-SIV-CMAC-256, -384 and -512 use AES-128, -192 and -256. Strings are octet
strings (NTS never passes partial octets). The functions are total on lists; RFC 5297
defines `dbl` and `ctrQ` on 128-bit blocks, `padding` on strings shorter than a block and
`xorend` for `len A ≥ len B`, and the theorems relating them to the RFC state those
domains as hypotheses (some list lemmas hold for every length). `s2v` is S2V for n ≥ 1
strings, the case SIV uses; RFC 5297's n = 0 case is not modeled. §7 limits S2V to 127
strings; `s2v` takes any number.
-/

namespace Ntp.Spec

/-- `<zero>` / `const_Zero`: 128 zero bits. -/
def zero16 : List UInt8 := zeros 16

/-- RFC 4493 `const_Rb` and the RFC 5297 §2.3 constant `0^120 10000111`. -/
def rb : List UInt8 := zeros 15 ++ [0x87]

/-- `S << 1` on a 128-bit string: shift left one bit, the leftmost bit falls off. -/
def shl1 (s : List UInt8) : List UInt8 := beBytes 16 (2 * beNat s)

/-- `MSB(S)`: the leftmost bit. -/
def msb (s : List UInt8) : Bool := decide (128 ≤ (s.headD 0).toNat)

/-- RFC 5297 §2.3 `dbl` (RFC 4493 §2.3 subkey step): shift, then XOR the constant when the
bit shifted off was one. -/
def dbl (s : List UInt8) : List UInt8 := if msb s then xorB (shl1 s) rb else shl1 s

/-- RFC 4493 §2.3 `Generate_Subkey`: `L = E(0)`, `K1 = dbl L`, `K2 = dbl K1`. -/
def subkeys (E : List UInt8 → List UInt8) : List UInt8 × List UInt8 :=
  (dbl (E zero16), dbl (dbl (E zero16)))

/-- RFC 4493 §2.4 `padding(x)` = RFC 5297 §2.1 `pad(X)`: `x || 10^i` to 128 bits. -/
def padding (x : List UInt8) : List UInt8 := x ++ [0x80] ++ zeros (15 - x.length)

/-- `M_1 ... M_k`: the first `k` 16-octet blocks. -/
def blocks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | k + 1, m => m.take 16 :: blocks k (m.drop 16)

/-- RFC 4493 §2.4 step 6, the loop: `Y := X XOR M_i; X := AES-128(K, Y)`. -/
def cbc (E : List UInt8 → List UInt8) : List UInt8 → List (List UInt8) → List UInt8
  | x, [] => x
  | x, m :: ms => cbc E (E (xorB x m)) ms

/-- RFC 4493 §2.4 AES-CMAC: `n = ⌈len/16⌉` (1 for the empty message), `flag` when the last
block is complete, `M_last` from `K1` or `padding` and `K2`, CBC over `M_1 ... M_{n-1}`,
`T = AES-128(K, M_last XOR X)`. -/
def cmac (E : List UInt8 → List UInt8) (m : List UInt8) : List UInt8 :=
  let n := if m.length = 0 then 1 else (m.length + 15) / 16
  let flag := m.length ≠ 0 ∧ m.length % 16 = 0
  let mn := m.drop (16 * (n - 1))
  let mlast := if flag then xorB mn (subkeys E).1 else xorB (padding mn) (subkeys E).2
  E (xorB mlast (cbc E zero16 (blocks (n - 1) m)))

/-- RFC 5297 §2.1 `A xorend B` (`len A ≥ len B`):
`leftmost(A, len A − len B) || (rightmost(A, len B) xor B)`. -/
def xorend (a b : List UInt8) : List UInt8 :=
  a.take (a.length - b.length) ++ xorB (a.drop (a.length - b.length)) b

/-- RFC 5297 §2.4 `S2V(K, S1, ..., Sn)` for `n ≥ 1`, with `S1 ... S(n-1)` the associated
data components and `Sn` the last string. -/
def s2v (E : List UInt8 → List UInt8) (ss : List (List UInt8)) (sn : List UInt8) :
    List UInt8 :=
  let d := ss.foldl (fun d s => xorB (dbl d) (cmac E s)) (cmac E zero16)
  cmac E (if 16 ≤ sn.length then xorend sn d else xorB (dbl d) (padding sn))

/-- RFC 5297 §2.6 `1^64 || 0^1 || 1^31 || 0^1 || 1^31`. -/
def ctrMask : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F, 0xFF, 0xFF, 0xFF, 0x7F, 0xFF, 0xFF, 0xFF]

/-- RFC 5297 §2.6 `Q = V bitand mask`, the initial counter. -/
def ctrQ (v : List UInt8) : List UInt8 := List.zipWith (· &&& ·) v ctrMask

end Ntp.Spec
