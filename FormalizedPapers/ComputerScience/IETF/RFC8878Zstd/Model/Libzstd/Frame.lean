/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `lib/decompress/zstd_decompress.c` from libzstd (https://github.com/meta/zstd), commit `f8745da6ff1ad1e7bab384bd1f9d742439278e99`, distributed under the BSD License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Bytes

/-!
# Model: libzstd 1.5.7 frame header and frame-size walk

A transcription of the libzstd decoder's frame-layer functions at the pinned revision
(the credit block above names the source file):

* `ZSTD_frameHeaderSize_internal`, `ZSTD_getFrameHeader_advanced` (format `ZSTD_f_zstd1`),
  `ZSTD_getFrameContentSize`;
* `ZSTD_getcBlockSize`, `readSkippableFrameSize`;
* `ZSTD_findFrameSizeInfo` and `ZSTD_findFrameCompressedSize`.

Widths: `size_t` and `U64` are 64-bit; every value below stays far under 2^64 except
`Frame_Content_Size`, which is read as a 64-bit value and kept as a `Nat` below 2^64.
`readSkippableFrameSize` adds two `U32` values with wraparound; that sum is modeled modulo
2^32. The legacy-format path (`ZSTD_LEGACY_SUPPORT`) is not modeled: the model is a build
without legacy support (`ZSTD_LEGACY_SUPPORT=0`), and that exclusion is a modeling boundary. Buffers are never null: the source's `src == NULL` error for a
positive `srcSize` (`ZSTD_getFrameHeader_advanced`) has no counterpart. Error codes are the
`ZSTD_ErrorCode` names the source returns.
-/

namespace Rfc8878Zstd.Libzstd

/-- The `ZSTD_ErrorCode` values these functions return. -/
inductive Err where
  | srcSize_wrong
  | prefix_unknown
  | frameParameter_unsupported
  | frameParameter_windowTooLarge
  | corruption_detected
  deriving DecidableEq, Repr

/-- `ZSTD_MAGICNUMBER`. -/
def zstdMagicNumber : Nat := 0xFD2FB528
/-- `ZSTD_MAGIC_SKIPPABLE_START`. -/
def zstdMagicSkippableStart : Nat := 0x184D2A50
/-- `ZSTD_SKIPPABLEHEADERSIZE`. -/
def zstdSkippableHeaderSize : Nat := 8
/-- `ZSTD_FRAMEIDSIZE`. -/
def zstdFrameIdSize : Nat := 4
/-- `ZSTD_WINDOWLOG_ABSOLUTEMIN`. -/
def zstdWindowLogAbsoluteMin : Nat := 10
/-- `ZSTD_WINDOWLOG_MAX` on a 64-bit build (`ZSTD_WINDOWLOG_MAX_64`). -/
def zstdWindowLogMax : Nat := 31
/-- `ZSTD_BLOCKSIZE_MAX`. -/
def zstdBlockSizeMax : Nat := 131072
/-- `ZSTD_blockHeaderSize`. -/
def zstdBlockHeaderSize : Nat := 3
/-- `ZSTD_CONTENTSIZE_UNKNOWN` = `(0ULL - 1)`. -/
def zstdContentSizeUnknown : Nat := 2 ^ 64 - 1
/-- `ZSTD_startingInputLength(ZSTD_f_zstd1)` = `ZSTD_FRAMEHEADERSIZE_PREFIX` = 5. -/
def minInputSize : Nat := 5

/-- `ZSTD_did_fieldSize`: bytes of `Dictionary_ID` by `Dictionary_ID_Flag`. -/
def zstdDidFieldSize (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

/-- `ZSTD_fcs_fieldSize`: bytes of `Frame_Content_Size` by `Frame_Content_Size_Flag`. -/
def zstdFcsFieldSize (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | _ => 8

/-- `(x & ZSTD_MAGIC_SKIPPABLE_MASK) == zstdMagicSkippableStart` for a `U32` `x`;
`ZSTD_MAGIC_SKIPPABLE_MASK` is `0xFFFFFFF0`, so the masked value is `x / 16 * 16`. -/
def isSkippable (x : Nat) : Bool := decide (x / 16 * 16 = zstdMagicSkippableStart)

/-- `ZSTD_frameHeaderSize_internal` for `srcSize >= minInputSize`, as a function of the
descriptor byte `fhd = src[minInputSize - 1]`. -/
def frameHeaderSizeOf (fhd : Nat) : Nat :=
  let dictID := fhd % 4
  let singleSegment := fhd / 32 % 2
  let fcsId := fhd / 64
  minInputSize + (1 - singleSegment) + zstdDidFieldSize dictID + zstdFcsFieldSize fcsId +
    (if singleSegment = 1 ∧ fcsId = 0 then 1 else 0)

/-- The header size read from `src[minInputSize - 1]`, without the `srcSize` check. Its only
caller, `ZSTD_getFrameHeader_advanced` (`getFrameHeader`), calls it after its own
`srcSize < minInputSize` branch, so the check cannot fire there
(`frameHeaderSizeInternal_eq`). -/
def frameHeaderSize (b : Bytes) : Nat := frameHeaderSizeOf (byteAt b (minInputSize - 1))

/-- `ZSTD_frameHeaderSize_internal(src, srcSize, ZSTD_f_zstd1)` in full:
`RETURN_ERROR_IF(srcSize < minInputSize, srcSize_wrong)`, then the size. -/
def frameHeaderSizeInternal (b : Bytes) : Except Err Nat :=
  if b.length < minInputSize then .error .srcSize_wrong else .ok (frameHeaderSize b)

theorem frameHeaderSizeInternal_eq (b : Bytes) (h : minInputSize ≤ b.length) :
    frameHeaderSizeInternal b = .ok (frameHeaderSize b) := by
  unfold frameHeaderSizeInternal
  rw [iteF (Nat.not_lt.mpr h)]

/-- The fields of `ZSTD_FrameHeader` the frame walk reads. -/
structure FrameHeader where
  /-- `frameType == ZSTD_skippableFrame`. -/
  skippable : Bool
  /-- `frameContentSize`. -/
  frameContentSize : Nat
  /-- `windowSize`. -/
  windowSize : Nat
  /-- `blockSizeMax`. -/
  blockSizeMax : Nat
  /-- `dictID`. -/
  dictID : Nat
  /-- `headerSize`. -/
  headerSize : Nat
  /-- `checksumFlag`. -/
  checksumFlag : Bool
  deriving DecidableEq, Repr

/-- The three outcomes of `ZSTD_getFrameHeader_advanced`: `0` with the header filled,
a positive "need this many bytes", or an error code. -/
inductive HeaderResult where
  | ok (fh : FrameHeader)
  | needMore (n : Nat)
  | err (e : Err)
  deriving DecidableEq, Repr

/-- The partial-magic check for `0 < srcSize < minInputSize`: the first bytes are copied over
a little-endian magic number and the result is compared with it. -/
def prefixMatches (b : Bytes) (magic : Nat) : Bool :=
  let k := min 4 b.length
  let v := (List.range 4).foldr
    (fun i acc => (if i < k then byteAt b i else magic / 256 ^ i % 256) + 256 * acc) 0
  decide (v = magic) || (decide (magic = zstdMagicSkippableStart) && isSkippable v)

/-- `ZSTD_getFrameHeader_advanced` with `format == ZSTD_f_zstd1`. -/
def getFrameHeader (b : Bytes) : HeaderResult :=
  let srcSize := b.length
  if srcSize < minInputSize then
    if srcSize > 0 ∧ prefixMatches b zstdMagicNumber = false ∧
        prefixMatches b zstdMagicSkippableStart = false then .err .prefix_unknown
    else .needMore minInputSize
  else if le b 0 4 ≠ zstdMagicNumber then
    if isSkippable (le b 0 4) then
      if srcSize < zstdSkippableHeaderSize then .needMore zstdSkippableHeaderSize
      else .ok { skippable := true, frameContentSize := le b zstdFrameIdSize 4,
                 windowSize := 0, blockSizeMax := 0,
                 dictID := le b 0 4 - zstdMagicSkippableStart,
                 headerSize := zstdSkippableHeaderSize, checksumFlag := false }
    else .err .prefix_unknown
  else
    let fhsize := frameHeaderSize b
    if srcSize < fhsize then .needMore fhsize
    else
      let fhdByte := byteAt b (minInputSize - 1)
      let dictIDSizeCode := fhdByte % 4
      let checksumFlag := fhdByte / 4 % 2
      let singleSegment := fhdByte / 32 % 2
      let fcsID := fhdByte / 64
      if fhdByte / 8 % 2 ≠ 0 then .err .frameParameter_unsupported
      else
        -- `if (!singleSegment) { wlByte = ip[pos++]; ... }`
        let windowLog := byteAt b minInputSize / 8 + zstdWindowLogAbsoluteMin
        if singleSegment = 0 ∧ windowLog > zstdWindowLogMax then
          .err .frameParameter_windowTooLarge
        else
          let pos := minInputSize + (1 - singleSegment)
          let windowSize0 :=
            if singleSegment = 0 then
              2 ^ windowLog + (2 ^ windowLog / 8) * (byteAt b minInputSize % 8)
            else 0
          let dictID := le b pos (zstdDidFieldSize dictIDSizeCode)
          let pos := pos + zstdDidFieldSize dictIDSizeCode
          let frameContentSize :=
            match fcsID with
            | 0 => if singleSegment = 1 then byteAt b pos else zstdContentSizeUnknown
            | 1 => le b pos 2 + 256
            | 2 => le b pos 4
            | _ => le b pos 8
          let windowSize := if singleSegment = 1 then frameContentSize else windowSize0
          .ok { skippable := false, frameContentSize, windowSize,
                blockSizeMax := min windowSize zstdBlockSizeMax, dictID,
                headerSize := fhsize, checksumFlag := decide (checksumFlag = 1) }

/-- `ZSTD_CONTENTSIZE_ERROR` = `(0ULL - 2)`. -/
def zstdContentSizeError : Nat := 2 ^ 64 - 2

/-- `ZSTD_getFrameContentSize(src, srcSize)` without legacy support: `ZSTD_CONTENTSIZE_ERROR`
unless the header parses, 0 for a skippable frame, otherwise the header's content size
(`ZSTD_CONTENTSIZE_UNKNOWN` when the frame declares none). -/
def getFrameContentSize (b : Bytes) : Nat :=
  match getFrameHeader b with
  | .ok fh => if fh.skippable then 0 else fh.frameContentSize
  | _ => zstdContentSizeError

/-- `ZSTD_getcBlockSize(ip, remaining, &bp)`: returns `(cSize, lastBlock)`, where `cSize` is
1 for an RLE block. -/
def getcBlockSize (b : Bytes) (ip remaining : Nat) : Except Err (Nat × Bool) :=
  if remaining < zstdBlockHeaderSize then .error .srcSize_wrong
  else
    let cBlockHeader := le b ip 3
    let cSize := cBlockHeader / 8
    let lastBlock := decide (cBlockHeader % 2 = 1)
    let blockType := cBlockHeader / 2 % 4
    if blockType = 1 then .ok (1, lastBlock)
    else if blockType = 3 then .error .corruption_detected
    else .ok (cSize, lastBlock)

/-- `readSkippableFrameSize`. `sizeU32 + zstdSkippableHeaderSize` is a `U32` sum. -/
def readSkippableFrameSize (b : Bytes) : Except Err Nat :=
  let srcSize := b.length
  if srcSize < zstdSkippableHeaderSize then .error .srcSize_wrong
  else
    let sizeU32 := le b zstdFrameIdSize 4
    if (sizeU32 + zstdSkippableHeaderSize) % 2 ^ 32 < sizeU32 then
      .error .frameParameter_unsupported
    else
      let skippableSize := zstdSkippableHeaderSize + sizeU32
      if skippableSize > srcSize then .error .srcSize_wrong else .ok skippableSize

/-- The block loop of `ZSTD_findFrameSizeInfo`: `ip` is the offset of the next block header and
`remaining` the bytes left (`srcSize - ip`). Returns the offset after the last block. -/
def blockLoop (b : Bytes) (ip remaining : Nat) : Except Err Nat :=
  match getcBlockSize b ip remaining with
  | .error e => .error e
  | .ok (cBlockSize, lastBlock) =>
    if zstdBlockHeaderSize + cBlockSize > remaining then .error .srcSize_wrong
    else
      let ip' := ip + zstdBlockHeaderSize + cBlockSize
      let remaining' := remaining - (zstdBlockHeaderSize + cBlockSize)
      if lastBlock then .ok ip' else blockLoop b ip' remaining'
termination_by remaining
decreasing_by
  simp only [zstdBlockHeaderSize] at *
  omega

/-- `ZSTD_findFrameSizeInfo(...).compressedSize` with format `ZSTD_f_zstd1`, which
`ZSTD_findFrameCompressedSize` returns. -/
def findFrameCompressedSize (b : Bytes) : Except Err Nat :=
  let srcSize := b.length
  if srcSize ≥ zstdSkippableHeaderSize ∧ isSkippable (le b 0 4) then readSkippableFrameSize b
  else
    match getFrameHeader b with
    | .err e => .error e
    | .needMore _ => .error .srcSize_wrong
    | .ok zfh =>
      match blockLoop b zfh.headerSize (srcSize - zfh.headerSize) with
      | .error e => .error e
      | .ok ip =>
        if zfh.checksumFlag then
          if srcSize - ip < 4 then .error .srcSize_wrong else .ok (ip + 4)
        else .ok ip

end Rfc8878Zstd.Libzstd
