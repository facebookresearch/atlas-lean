/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Bytes

/-!
# RFC 8878 §3.1: frames, frame headers and block headers

An executable reading of RFC 8878 §3.1.1 (Zstandard frames), §3.1.1.1 (frame header),
§3.1.1.2 (blocks) and §3.1.2 (skippable frames). Block contents are not decoded here: the
frame layer needs only block headers to find where a frame ends, which is what a
frame-size walk computes.
-/

namespace Rfc8878Zstd.Spec

/-- §3.1.1: `Magic_Number`, little-endian. -/
def zstdMagic : Nat := 0xFD2FB528

/-- §3.1.2: skippable frames use any magic from `0x184D2A50` to `0x184D2A5F`. -/
def isSkippableMagic (m : Nat) : Bool := decide (0x184D2A50 ≤ m) && decide (m ≤ 0x184D2A5F)

/-- §3.1.1.1.1, Table 3: the fields of `Frame_Header_Descriptor`. -/
structure Descriptor where
  /-- `Frame_Content_Size_Flag` (bits 7-6). -/
  fcsFlag : Nat
  /-- `Single_Segment_Flag` (bit 5). -/
  singleSegment : Bool
  /-- `Unused_Bit` (bit 4). -/
  unusedBit : Bool
  /-- `Reserved_Bit` (bit 3). -/
  reservedBit : Bool
  /-- `Content_Checksum_Flag` (bit 2). -/
  checksum : Bool
  /-- `Dictionary_ID_Flag` (bits 1-0). -/
  dictIdFlag : Nat
  deriving DecidableEq, Repr

/-- Bit `k` of `d` as a Boolean. -/
def bit (d k : Nat) : Bool := decide (d / 2 ^ k % 2 = 1)

/-- §3.1.1.1.1: bits 7-6, 5, 4, 3, 2 and 1-0 of the descriptor byte. -/
def Descriptor.ofByte (d : Nat) : Descriptor where
  fcsFlag := d / 64 % 4
  singleSegment := bit d 5
  unusedBit := bit d 4
  reservedBit := bit d 3
  checksum := bit d 2
  dictIdFlag := d % 4

/-- §3.1.1.1.1.1, Table 4: `FCS_Field_Size`. -/
def fcsFieldSize (flag : Nat) (singleSegment : Bool) : Nat :=
  match flag with
  | 0 => if singleSegment then 1 else 0
  | 1 => 2
  | 2 => 4
  | _ => 8

/-- §3.1.1.1.1.6, Table 5: `DID_Field_Size`. -/
def didFieldSize (flag : Nat) : Nat :=
  match flag with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

/-- §3.1.1.1.2: `Window_Size` from a `Window_Descriptor` byte. -/
def windowSizeOf (wd : Nat) : Nat :=
  let windowLog := 10 + wd / 8
  let windowBase := 2 ^ windowLog
  let windowAdd := (windowBase / 8) * (wd % 8)
  windowBase + windowAdd

/-- §3.1.1.1: the length of `Frame_Header` (descriptor included, magic excluded). -/
def headerFieldsLength (d : Descriptor) : Nat :=
  1 + (if d.singleSegment then 0 else 1) + didFieldSize d.dictIdFlag +
    fcsFieldSize d.fcsFlag d.singleSegment

/-- A parsed frame header. `length` counts the magic number and every header field, so the
first block header starts at offset `length`. -/
structure Header where
  /-- `Frame_Header_Descriptor`. -/
  desc : Descriptor
  /-- `Window_Descriptor`, absent with `Single_Segment_Flag`. -/
  windowDescriptor : Option Nat
  /-- `Dictionary_ID` (0 when absent). -/
  dictionaryId : Nat
  /-- `Frame_Content_Size`, when present. -/
  contentSize : Option Nat
  /-- The header length in bytes, magic number included. -/
  length : Nat
  deriving DecidableEq, Repr

/-- Why a buffer does not hold a well-formed frame. -/
inductive Error where
  | truncated
  | unknownMagic
  | reservedBit
  | reservedBlockType
  | blockTooLarge
  deriving DecidableEq, Repr

/-- The header fields at offset 0, read without validation (see `parseHeader`). -/
def headerOf (b : Bytes) : Header :=
  let d := Descriptor.ofByte (byteAt b 4)
  let didPos := if d.singleSegment then 5 else 6
  let didSize := didFieldSize d.dictIdFlag
  let fcsPos := didPos + didSize
  let fcsSize := fcsFieldSize d.fcsFlag d.singleSegment
  { desc := d
    windowDescriptor := if d.singleSegment then none else some (byteAt b 5)
    dictionaryId := le b didPos didSize
    contentSize :=
      if fcsSize = 0 then none
      else some (le b fcsPos fcsSize + (if fcsSize = 2 then 256 else 0))
    length := 4 + headerFieldsLength d }

/-- §3.1.1, §3.1.1.1: parse the magic number and frame header at offset 0.

* §3.1.1.1.1.4: the reserved bit must be zero ("a decoder ... must ensure it is not set").
* §3.1.1.1.1.3: the unused bit is not interpreted.
* §3.1.1.1.4: a 2-byte `Frame_Content_Size` carries an offset of 256. -/
def parseHeader (b : Bytes) : Except Error Header :=
  if b.length < 5 then .error .truncated
  else if le b 0 4 ≠ zstdMagic then .error .unknownMagic
  else if b.length < 4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4)) then
    .error .truncated
  else if (Descriptor.ofByte (byteAt b 4)).reservedBit then .error .reservedBit
  else .ok (headerOf b)

/-- §3.1.1.1.2: `Window_Size`. With `Single_Segment_Flag` set it is `Frame_Content_Size`,
which is then always present. -/
def Header.windowSize (h : Header) : Nat :=
  match h.windowDescriptor with
  | some wd => windowSizeOf wd
  | none => h.contentSize.getD 0

/-- §3.1.1.2.4: `Block_Maximum_Size`, the smaller of `Window_Size` and 128 KB. -/
def Header.blockMaximumSize (h : Header) : Nat := min h.windowSize 131072

/-- §3.1.1.2, Table 9: the fields of a 3-byte block header. -/
structure BlockHeader where
  /-- `Last_Block`. -/
  last : Bool
  /-- `Block_Type`. -/
  type : Nat
  /-- `Block_Size`. -/
  size : Nat
  deriving DecidableEq, Repr

/-- §3.1.1.2: bit 0, bits 1-2 and bits 3-23. -/
def BlockHeader.ofNat (v : Nat) : BlockHeader where
  last := decide (v % 2 = 1)
  type := v / 2 % 4
  size := v / 8

/-- §3.1.1.2.2: the number of `Block_Content` bytes. An RLE block (type 1) carries one byte;
raw and compressed blocks carry `Block_Size` bytes. -/
def BlockHeader.contentLength (bh : BlockHeader) : Nat :=
  if bh.type = 1 then 1 else bh.size

/-- The decompressed size of a block, or for a compressed block its guaranteed maximum
(§3.1.1.2.4: `Block_Maximum_Size` bounds the decompressed size of every block). -/
def BlockHeader.decodedBound (bh : BlockHeader) (blockMax : Nat) : Nat :=
  if bh.type = 2 then blockMax else bh.size

/-- §3.1.1.2: walk the blocks starting at `pos`. With `limit = some m`, every block's
`Block_Size` and `Block_Content` length must be at most `m` (§3.1.1.2.4: "This maximum is
applicable to both the decompressed size and the compressed size of any block in the frame").
For raw and RLE blocks that checks both sizes; for a compressed block it checks the compressed
size only, since its decompressed size needs decoding. Returns the offset just past the last
block and the headers walked, in order. -/
def walkBlocks (b : Bytes) (limit : Option Nat) (pos : Nat) :
    Except Error (Nat × List BlockHeader) :=
  if b.length < pos + 3 then .error .truncated
  else
    let bh := BlockHeader.ofNat (le b pos 3)
    if bh.type = 3 then .error .reservedBlockType
    else if (match limit with
        | some m => decide (m < bh.size) || decide (m < bh.contentLength)
        | none => false) then
      .error .blockTooLarge
    else
      let next := pos + 3 + bh.contentLength
      if b.length < next then .error .truncated
      else if bh.last then .ok (next, [bh])
      else
        match walkBlocks b limit next with
        | .ok (e, hs) => .ok (e, bh :: hs)
        | .error err => .error err
termination_by b.length - pos

/-- §3.1.1: the length of the Zstandard frame at offset 0 (header, blocks and the optional
4-byte `Content_Checksum`). `enforceBlockMax` adds the `Block_Maximum_Size` limit. -/
def zstdFrameLength (b : Bytes) (enforceBlockMax : Bool) : Except Error Nat :=
  match parseHeader b with
  | .error e => .error e
  | .ok h =>
    match walkBlocks b (if enforceBlockMax then some h.blockMaximumSize else none) h.length with
    | .error e => .error e
    | .ok (e, _) =>
      let total := e + (if h.desc.checksum then 4 else 0)
      if b.length < total then .error .truncated else .ok total

/-- §3.1.2: a skippable frame is the magic, a 4-byte little-endian `Frame_Size` and
`Frame_Size` bytes of user data. -/
def skippableFrameLength (b : Bytes) : Except Error Nat :=
  if b.length < 8 then .error .truncated
  else
    let n := 8 + le b 4 4
    if b.length < n then .error .truncated else .ok n

/-- §3.1: the length of the frame at offset 0, of either kind. -/
def frameLength (b : Bytes) (enforceBlockMax : Bool := true) : Except Error Nat :=
  if 4 ≤ b.length ∧ isSkippableMagic (le b 0 4) = true then skippableFrameLength b
  else zstdFrameLength b enforceBlockMax

/-- The decompressed-size bound of a Zstandard frame (§3.1.1.2.4): raw and RLE blocks
regenerate exactly `Block_Size` bytes and a compressed block at most `Block_Maximum_Size`. -/
def decodedBound (b : Bytes) : Option Nat :=
  match parseHeader b with
  | .error _ => none
  | .ok h =>
    match walkBlocks b (some h.blockMaximumSize) h.length with
    | .error _ => none
    | .ok (_, hs) => some ((hs.map (·.decodedBound h.blockMaximumSize)).foldr (· + ·) 0)

end Rfc8878Zstd.Spec
