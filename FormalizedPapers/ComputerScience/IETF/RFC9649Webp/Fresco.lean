/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `imagepipeline-base/src/main/java/com/facebook/imageutils/WebpUtil.kt`, `imagepipeline-base/src/main/java/com/facebook/imagepipeline/image/EncodedImage.java` and `fbcore/src/main/java/com/facebook/common/memory/PooledByteBufferInputStream.java` from Fresco (https://github.com/meta/fresco), commit `c9e6a0d4424d196e6ac707aa970be4f2ed8703a6`, distributed under the MIT License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9649Webp.Spec

/-!
# Fresco's WebP dimension reader

`WebpUtil.getSize` transcribed over the stream `EncodedImage.getInputStream` returns for a
pooled buffer, `PooledByteBufferInputStream`. Kotlin `Int` arithmetic is `Nat` arithmetic here:
every value the model keeps is at most `2 ^ 24`.
-/

namespace OracleReuse.WebP.Fresco

open OracleReuse.WebP

/-- A `PooledByteBufferInputStream` over `data`, at offset `pos`. -/
structure Stream where
  /-- The pooled buffer's octets. -/
  data : List UInt8
  /-- The stream's offset. -/
  pos : Nat

/-- `getNextByteAsInt`, that is `read() and 0xFF`: the next octet, or `255` once the stream is
exhausted and `read()` returns `-1`. -/
def nextByte (s : Stream) : Nat × Stream :=
  match s.data[s.pos]? with
  | some b => (b.toNat, ⟨s.data, s.pos + 1⟩)
  | none => (255, s)

/-- `read(buffer)`: copies the next `min buffer.size available` octets over the start of
`buffer` and leaves the rest of it unchanged; with nothing available it changes nothing. Its
return value is unused. -/
def readBuffer (s : Stream) (buffer : List UInt8) : List UInt8 × Stream :=
  ((s.data.drop s.pos).take buffer.length ++ buffer.drop ((s.data.drop s.pos).take buffer.length).length,
    ⟨s.data, s.pos + ((s.data.drop s.pos).take buffer.length).length⟩)

/-- `skip(n)`: advances by `min n available`. The count comes from at most `n` octets past the
offset (`skip_pos` restates it as `min`), so a skip never walks the rest of the buffer. -/
def skip (s : Stream) (n : Nat) : Stream := ⟨s.data, s.pos + ((s.data.drop s.pos).take n).length⟩

/-- `skip` advances by `min n available`, as `PooledByteBufferInputStream.skip` does. -/
theorem skip_pos (s : Stream) (n : Nat) :
    (skip s n).pos = s.pos + min n (s.data.length - s.pos) := by
  simp [skip, List.length_take, List.length_drop]

/-- `getInt`, whose value both callers discard: four `getNextByteAsInt` calls. -/
def skipInt (s : Stream) : Stream := (nextByte (nextByte (nextByte (nextByte s).2).2).2).2

/-- `get2BytesAsInt`: `(byte2 shl 8) or byte1`. -/
def get2BytesAsInt (s : Stream) : Nat × Stream :=
  let (byte1, s) := nextByte s
  let (byte2, s) := nextByte s
  ((byte2 <<< 8) ||| byte1, s)

/-- `read3Bytes`: `(byte3 shl 16) or (byte2 shl 8) or byte1`. -/
def read3Bytes (s : Stream) : Nat × Stream :=
  let (byte1, s) := nextByte s
  let (byte2, s) := nextByte s
  let (byte3, s) := nextByte s
  ((byte3 <<< 16) ||| (byte2 <<< 8) ||| byte1, s)

/-- `getVP8Dimension`: skips the chunk size and the 3-octet frame tag, checks the start code, and
returns the two 16-bit fields. -/
def vp8Dimension (s : Stream) : Option (Nat × Nat) :=
  let s := skip s 7
  let (sign1, s) := nextByte s
  let (sign2, s) := nextByte s
  let (sign3, s) := nextByte s
  if sign1 ≠ 0x9D ∨ sign2 ≠ 0x01 ∨ sign3 ≠ 0x2A then none
  else
    let (width, s) := get2BytesAsInt s
    let (height, _) := get2BytesAsInt s
    some (width, height)

/-- `getVP8LDimension`. Kotlin's infix `and`, `shl`, `or` and `shr` share one precedence and
associate to the left, so the source's expressions group as the parentheses here show. -/
def vp8lDimension (s : Stream) : Option (Nat × Nat) :=
  let s := skipInt s
  let (check, s) := nextByte s
  if check ≠ 0x2F then none
  else
    let (data1, s) := nextByte s
    let (data2, s) := nextByte s
    let (data3, s) := nextByte s
    let (data4, _) := nextByte s
    some ((((data2 &&& 0x3F) <<< 8) ||| data1) + 1,
      ((((data4 &&& 0x0F) <<< 10) ||| (data3 <<< 2)) ||| ((data2 &&& 0xC0) >>> 6)) + 1)

/-- `getVP8XDimension`: skips the chunk size, the flags and the reserved bits, then reads two
24-bit fields. -/
def vp8xDimension (s : Stream) : Nat × Nat :=
  let s := skip s 8
  let (width, s) := read3Bytes s
  let (height, _) := read3Bytes s
  (width + 1, height + 1)

/-- `getSize`. `compare` and the `when` over `getHeader` compare the four header octets with
ASCII strings, which is octet equality. -/
def getSize (file : List UInt8) : Option (Nat × Nat) :=
  let (header, s) := readBuffer ⟨file, 0⟩ [0, 0, 0, 0]
  if header ≠ riff then none
  else
    let s := skipInt s
    let (header, s) := readBuffer s header
    if header ≠ webp then none
    else
      let (header, s) := readBuffer s header
      if header = vp8 then vp8Dimension s
      else if header = vp8l then vp8lDimension s
      else if header = vp8x then some (vp8xDimension s)
      else none

end OracleReuse.WebP.Fresco
