/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.FrameProps
import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Model.Libzstd.Frame

/-!
# Frame-layer test vectors

Concrete frames run through the specification and the libzstd model, checked by the kernel.
`empty` is what the reference encoder writes for empty input with checksums on; the others
are edits of it that exercise the reserved and unused bits and a wide window.
-/

namespace Rfc8878Zstd.Examples.Frames

open Rfc8878Zstd Rfc8878Zstd.Spec

/-- `28 B5 2F FD | 24 | 00 | 01 00 00 | 99 E9 D8 51`: single segment, checksum flag,
`Frame_Content_Size = 0`, one empty last Raw block, `Content_Checksum`. -/
def empty : Bytes := [0x28, 0xB5, 0x2F, 0xFD, 0x24, 0x00, 0x01, 0x00, 0x00, 0x99, 0xE9, 0xD8, 0x51]

/-- `empty` with the unused bit (descriptor bit 4) set. -/
def unusedSet : Bytes :=
  [0x28, 0xB5, 0x2F, 0xFD, 0x34, 0x00, 0x01, 0x00, 0x00, 0x99, 0xE9, 0xD8, 0x51]

/-- `empty` with the reserved bit (descriptor bit 3) set. -/
def reservedSet : Bytes :=
  [0x28, 0xB5, 0x2F, 0xFD, 0x2C, 0x00, 0x01, 0x00, 0x00, 0x99, 0xE9, 0xD8, 0x51]

/-- A non-single-segment frame with `Window_Descriptor = 0x8F` (exponent 17, mantissa 7:
`Window_Size = 2^27 + 7·2^24`), a 2-byte `Frame_Content_Size` of 256 and one RLE block of 256
bytes. -/
def wideWindow : Bytes :=
  [0x28, 0xB5, 0x2F, 0xFD, 0x44, 0x8F, 0x00, 0x00, 0x03, 0x08, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00]

/-- A single-segment frame with `Frame_Content_Size = 0`, so `Window_Size` and
`Block_Maximum_Size` are 0, holding one RLE block of `Block_Size` 0: its compressed size, 1,
exceeds `Block_Maximum_Size`. -/
def zeroWindowRle : Bytes :=
  [0x28, 0xB5, 0x2F, 0xFD, 0x24, 0x00, 0x03, 0x00, 0x00, 0x41, 0x99, 0xE9, 0xD8, 0x51]

-- the specification
example : (frameLength zeroWindowRle).toOption = none := by decide +kernel
example : (frameLength zeroWindowRle false).toOption = some 14 := by decide +kernel
example : (frameLength empty).toOption = some 13 := by decide +kernel
example : decodedBound empty = some 0 := by decide +kernel
example : (frameLength unusedSet).toOption = some 13 := by decide +kernel
example : (frameLength reservedSet).toOption = none := by decide +kernel
example : (frameLength wideWindow).toOption = some 16 := by decide +kernel
example : (parseHeader wideWindow).toOption.map Header.windowSize = some (2 ^ 27 + 7 * 2 ^ 24) := by
  decide +kernel

-- libzstd `ZSTD_findFrameCompressedSize`
example : (Libzstd.findFrameCompressedSize empty).toOption = some 13 := by decide +kernel
example : (Libzstd.findFrameCompressedSize unusedSet).toOption = some 13 := by decide +kernel
example : (Libzstd.findFrameCompressedSize reservedSet).toOption = none := by decide +kernel

end Rfc8878Zstd.Examples.Frames
