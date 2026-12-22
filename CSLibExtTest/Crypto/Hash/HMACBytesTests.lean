/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.HMACBytes
public meta import CSLibExt.Crypto.Hash.HMACBytes

/-!
# Tests for HMAC and MGF1 over bytes

`tag` is HMAC for an arbitrary hash function on byte strings, so it is checked against the
HMAC-SHA-256 test cases 1, 2, 3 and 6 of RFC 4231 (Sections 4.2, 4.3, 4.4 and 4.7), with a SHA-256
written out in this file (FIPS 180-4; checked on the empty string and on `abc`). Test case 6 has a
131-byte key, which exercises the hashing of a key longer than the block (64 bytes). `mgf1` is
checked on the output of MGF1 of RFC 8017, Appendix B.2.1, computed independently with Python's
`hashlib` and on the counter encoding. The hash `H` of `hmacAndMGF1` is the length-strengthened
Merkle–Damgård hash, which is not SHA-256, so the vectors test the generic `tag` and `mgf1`.
-/

@[expose] public section

namespace Cslib.Crypto.HMACBytesTests

open Cslib.Crypto.HMACBytes

/-- The SHA-256 round constants. -/
def roundConstants : Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
    0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
    0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
    0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
    0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
    0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2]

/-- Rotate a word right. -/
def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message schedule of a 64-byte block. -/
def schedule (block : List UInt8) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for i in [0:16] do
    let b := fun j => (block.getD (4 * i + j) 0).toUInt32
    w := w.push ((b 0 <<< 24) ||| (b 1 <<< 16) ||| (b 2 <<< 8) ||| b 3)
  for i in [16:64] do
    let w2 := w[i - 2]!
    let w15 := w[i - 15]!
    let s1 := rotr w2 17 ^^^ rotr w2 19 ^^^ (w2 >>> 10)
    let s0 := rotr w15 7 ^^^ rotr w15 18 ^^^ (w15 >>> 3)
    w := w.push (s1 + w[i - 7]! + s0 + w[i - 16]!)
  return w

/-- The SHA-256 compression function on a chaining value and a 64-byte block. -/
def compress (h : Array UInt32) (block : List UInt8) : Array UInt32 := Id.run do
  let w := schedule block
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut k := h[7]!
  for i in [0:64] do
    let t1 := k + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ ((~~~e) &&& g)) +
      roundConstants[i]! + w[i]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    k := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + k]

/-- Pad a message to a multiple of 64 bytes: `0x80`, zeros, then the bit length in eight bytes. -/
def padMessage (msg : List UInt8) : List UInt8 :=
  let l := msg.length
  msg ++ [0x80] ++ List.replicate ((119 - l % 64) % 64) 0 ++
    (List.range 8).reverse.map fun i => UInt8.ofNat ((8 * l / 2 ^ (8 * i)) % 256)

/-- SHA-256 on byte strings. -/
def sha256 (msg : List UInt8) : List UInt8 :=
  let padded := padMessage msg
  let init : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f,
    0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  let final := (List.range (padded.length / 64)).foldl
    (fun h i => compress h ((padded.drop (64 * i)).take 64)) init
  final.toList.flatMap fun (x : UInt32) =>
    [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- The bytes of a hexadecimal string. -/
def hex (s : String) : List UInt8 :=
  let digit := fun c : Char => if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i =>
    UInt8.ofNat (16 * digit cs[2 * i]! + digit cs[2 * i + 1]!)

/-- The bytes of an ASCII string. -/
def ascii (s : String) : List UInt8 := s.toUTF8.toList

-- SHA-256 on the empty string and on `abc` (FIPS 180-4).
#guard sha256 [] = hex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256 (ascii "abc") =
  hex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

-- RFC 4231, Section 4.2, Test Case 1.
#guard tag sha256 64 (List.replicate 20 0x0b) (ascii "Hi There") =
  hex "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"

-- RFC 4231, Section 4.3, Test Case 2.
#guard tag sha256 64 (ascii "Jefe") (ascii "what do ya want for nothing?") =
  hex "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"

-- RFC 4231, Section 4.4, Test Case 3.
#guard tag sha256 64 (List.replicate 20 0xaa) (List.replicate 50 0xdd) =
  hex "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"

-- RFC 4231, Section 4.7, Test Case 6: a key longer than the block is hashed first.
#guard tag sha256 64 (List.replicate 131 0xaa)
    (ascii "Test Using Larger Than Block-Size Key - Hash Key First") =
  hex "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"

-- The prepared key of Test Case 6 is the 32-byte digest of the key, zero-padded to 64 bytes.
#guard normalizeKey sha256 64 (List.replicate 131 0xaa) =
  sha256 (List.replicate 131 0xaa) ++ List.replicate 32 0
#guard (normalizeKey sha256 64 (ascii "Jefe")).length = 64

-- The counter of MGF1 is four bytes, big-endian.
#guard counter4 0 = [0, 0, 0, 0]
#guard counter4 1 = [0, 0, 0, 1]
#guard counter4 258 = [0, 0, 1, 2]
#guard counter4 0x01020304 = [1, 2, 3, 4]

-- MGF1 with SHA-256 (RFC 8017, Appendix B.2.1) on the seed `bar`: 50 bytes need two blocks.
#guard mgf1 sha256 32 (ascii "bar") 50 =
  hex ("382576a7841021cc28fc4c0948753fb8312090cea942ea4c4e735d10dc724b155f9f6069f289d61daca0cb" ++
    "814502ef04eae1")
-- A mask shorter than a digest is a prefix of the first block; a mask of length 0 is empty.
#guard mgf1 sha256 32 (ascii "foo") 3 = hex "3bdaba"
#guard mgf1 sha256 32 (ascii "foo") 0 = []

-- The length lemmas, for a hash returning four zero bytes.
example (K m : List UInt8) : (tag (fun _ => List.replicate 4 0) 8 K m).length = 4 :=
  length_tag _ 8 4 (fun _ => by simp) K m

example (z : List UInt8) (ℓ : ℕ) : (mgf1 (fun _ => List.replicate 4 0) 4 z ℓ).length = ℓ :=
  length_mgf1 _ 4 (by norm_num) (fun _ => by simp) z ℓ

example : (normalizeKey (fun _ => List.replicate 4 0) 8 (List.replicate 9 1)).length = 8 :=
  length_normalizeKey _ 8 _ (fun _ => by simp)

end Cslib.Crypto.HMACBytesTests
