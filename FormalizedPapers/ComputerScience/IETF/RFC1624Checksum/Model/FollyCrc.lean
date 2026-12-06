/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`folly/hash/Checksum.cpp` (https://github.com/meta/folly, commit ca2c42654c9b1e593f9dafc3d510474491342cb0):
Copyright (c) Meta Platforms, Inc. and affiliates.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

/-!
# folly's software CRC-32C and CRC-32 (`folly/hash/Checksum.cpp`)

Transcription of `CrcSwTable` and `crc_sw` (the slice-by-4 software path that
`crc32c_sw` and `crc32_sw` instantiate) at `uint32_t`/`uint8_t` widths. folly's
`crc32c(data, nbytes, startingChecksum)` and `crc32(...)` return the raw register: callers
pass `~0U` (the default) and complement the result themselves, as `crc32_type` does.
-/

namespace RfcCsum.Folly

/-- One iteration of the table constructor's bit loop (Checksum.cpp:231-234):
`crc = (crc & 1) ? (crc >> 1) ^ CRC_POLYNOMIAL_BIT_REVERSED : (crc >> 1);`. -/
def tableBit (P crc : UInt32) : UInt32 :=
  if crc &&& 1 = 0 then crc >>> 1 else (crc >>> 1) ^^^ P

/-- Eight iterations. -/
def tableBits (P : UInt32) : Nat → UInt32 → UInt32
  | 0, c => c
  | n + 1, c => tableBits P n (tableBit P c)

/-- `entries[0][i]` (Checksum.cpp:229-236): the CRC of octet `i` from register 0. -/
def entry0 (P : UInt32) (i : Nat) : UInt32 := tableBits P 8 i.toUInt32

/-- `entries[k][i]`, with `entries[k + 1][i] = (v >> 8) ^ entries[0][v & 0xFF]` for
`v = entries[k][i]` (Checksum.cpp:237-242). -/
def entry (P : UInt32) : Nat → Nat → UInt32
  | 0, i => entry0 P i
  | k + 1, i =>
    let v := entry P k i
    (v >>> 8) ^^^ entry0 P (v &&& 0xFF).toNat

/-- The trailing byte loop (Checksum.cpp:266-268):
`crc = table.entries[0][(crc ^ data[i]) & 0xFF] ^ (crc >> 8);`. -/
def byteStep (P crc : UInt32) (b : UInt8) : UInt32 :=
  entry P 0 ((crc ^^^ b.toUInt32) &&& 0xFF).toNat ^^^ (crc >>> 8)

/-- `crc_sw` (Checksum.cpp:248-270): four octets per iteration while at least four remain
(`b_k = data[k] ^ (uint8_t)(crc >> 8k)`, then
`crc = entries[3][b0] ^ entries[2][b1] ^ entries[1][b2] ^ entries[0][b3]`), then the byte
loop. -/
def crcSw (P : UInt32) : List UInt8 → UInt32 → UInt32
  | b0 :: b1 :: b2 :: b3 :: rest, crc =>
    let x0 := b0 ^^^ crc.toUInt8
    let x1 := b1 ^^^ (crc >>> 8).toUInt8
    let x2 := b2 ^^^ (crc >>> 16).toUInt8
    let x3 := b3 ^^^ (crc >>> 24).toUInt8
    crcSw P rest (entry P 3 x0.toNat ^^^ entry P 2 x1.toNat ^^^ entry P 1 x2.toNat ^^^
      entry P 0 x3.toNat)
  | rest, crc => rest.foldl (byteStep P) crc

/-- `crc32c_sw` (Checksum.cpp:272-277). -/
def crc32cSw (data : List UInt8) (start : UInt32) : UInt32 := crcSw 0x82F63B78 data start

/-- `crc32_sw` (Checksum.cpp:279-284). -/
def crc32Sw (data : List UInt8) (start : UInt32) : UInt32 := crcSw 0xEDB88320 data start

/-- `crc32_type` (Checksum.cpp:404-407) over the software path: `~crc32(data, n, start)`, with
`start` passed to `crc32` unchanged. Its default `startingChecksum` is `~0U` (Checksum.h:58-59). -/
def crc32TypeSw (data : List UInt8) (start : UInt32) : UInt32 := ~~~(crc32Sw data start)

end RfcCsum.Folly
