/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 3533 §6: the page checksum

"a 32 bit CRC checksum of the page (including header with zero CRC field and page
content). The generator polynomial is 0x04c11db7." Verified erratum 8825 clarifies that
the page content is included; Reported erratum 8824 (not adopted) adds that the CRC is
the unreflected, MSB-first algorithm, which is the reading every Ogg implementation
uses. The definition below is the bit-serial shift register of polynomial division:
initial value 0, no reflection, no final XOR, each octet entering most significant
bit first.
-/

namespace OggOpus

/-- RFC 3533 §6 generator polynomial, MSB-first (x^32 is implicit). -/
def crcPoly : BitVec 32 := 0x04c11db7#32

/-- One step of MSB-first polynomial division: the next message bit enters at x^31. -/
def crcBitStep (r : BitVec 32) (bit : Bool) : BitVec 32 :=
  if r.msb ^^ bit then (r <<< 1) ^^^ crcPoly else r <<< 1

/-- The bits of an octet, most significant first. -/
def octetBits (b : UInt8) : List Bool :=
  [7, 6, 5, 4, 3, 2, 1, 0].map fun i => b.toNat.testBit i

/-- The register after feeding `bytes` to a register holding `r`. -/
def crcFrom (r : BitVec 32) (bytes : List UInt8) : BitVec 32 :=
  (bytes.flatMap octetBits).foldl crcBitStep r

/-- RFC 3533 page CRC of a byte string: initial value 0, no final XOR. -/
def crcSpec (bytes : List UInt8) : BitVec 32 := crcFrom 0#32 bytes

end OggOpus
