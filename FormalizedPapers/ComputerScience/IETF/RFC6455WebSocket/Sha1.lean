/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# SHA-1 (FIPS 180-4 §6.1, RFC 3174)

An executable SHA-1 over octet lists, written with structural recursion only so that the kernel
can evaluate it (`decide +kernel` checks the RFC 6455 handshake example and the FIPS 180-4
"abc" vector in the tests). SHA-1 is used only as RFC 6455 §4.2.2 specifies it; nothing here
depends on its cryptographic properties.
-/

set_option autoImplicit false

namespace Rfc6455.Sha1

/-- Rotate a 32-bit word left. -/
def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- Big-endian word from four octets. -/
def word (a b c d : UInt8) : UInt32 :=
  (a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32

/-- Big-endian octets of a word. -/
def wordBytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- The first sixteen words of a 64-octet block. -/
def blockWords : List UInt8 → List UInt32
  | a :: b :: c :: d :: rest => word a b c d :: blockWords rest
  | _ => []

/-- FIPS 180-4 §6.1.2 step 1: extend the schedule to 80 words. `ws` holds the newest word first. -/
def schedule : Nat → List UInt32 → List UInt32
  | 0, ws => ws
  | n + 1, ws =>
    let w := rotl (ws.getD 2 0 ^^^ ws.getD 7 0 ^^^ ws.getD 13 0 ^^^ ws.getD 15 0) 1
    schedule n (w :: ws)

/-- §4.1.1 round function and §4.2.1 constant for round `t`. -/
def fk (t : Nat) (b c d : UInt32) : UInt32 × UInt32 :=
  if t < 20 then ((b &&& c) ||| (~~~b &&& d), 0x5A827999)
  else if t < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
  else if t < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
  else (b ^^^ c ^^^ d, 0xCA62C1D6)

/-- The working variables `a, b, c, d, e`. -/
structure State where
  /-- Working variable a (or hash word H0). -/
  a : UInt32
  /-- Working variable b (or H1). -/
  b : UInt32
  /-- Working variable c (or H2). -/
  c : UInt32
  /-- Working variable d (or H3). -/
  d : UInt32
  /-- Working variable e (or H4). -/
  e : UInt32

/-- §6.1.2 step 3: the 80 rounds over the schedule (oldest word first). -/
def rounds : Nat → List UInt32 → State → State
  | _, [], s => s
  | t, w :: ws, s =>
    let (f, k) := fk t s.b s.c s.d
    let temp := rotl s.a 5 + f + s.e + k + w
    rounds (t + 1) ws ⟨temp, s.a, rotl s.b 30, s.c, s.d⟩

/-- Process one block. -/
def compress (h : State) (block : List UInt8) : State :=
  let ws := (schedule 64 (blockWords block).reverse).reverse
  let s := rounds 0 ws h
  ⟨h.a + s.a, h.b + s.b, h.c + s.c, h.d + s.d, h.e + s.e⟩

/-- Split into 64-octet blocks (`fuel` bounds the number of blocks). -/
def blocks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | _, [] => []
  | n + 1, m => m.take 64 :: blocks n (m.drop 64)

/-- §5.1.1 padding: a one bit, zeros, and the 64-bit big-endian bit length. -/
def pad (m : List UInt8) : List UInt8 :=
  let zeros := (119 - m.length % 64) % 64
  let bits := 8 * m.length
  m ++ [0x80] ++ List.replicate zeros 0 ++
    (List.range 8).reverse.map (fun i => (bits / 2 ^ (8 * i) % 256).toUInt8)

/-- §5.3.1 initial hash value. -/
def init : State := ⟨0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0⟩

/-- SHA-1 digest (20 octets). -/
def sha1 (m : List UInt8) : List UInt8 :=
  let p := pad m
  let h := (blocks (p.length / 64) p).foldl compress init
  wordBytes h.a ++ wordBytes h.b ++ wordBytes h.c ++ wordBytes h.d ++ wordBytes h.e

end Rfc6455.Sha1
