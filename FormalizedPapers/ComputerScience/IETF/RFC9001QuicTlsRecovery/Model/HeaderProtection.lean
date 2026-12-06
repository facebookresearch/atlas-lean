/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/codec/PacketNumberCipher.cpp`, `quic/codec/Types.h`, `quic/codec/Decode.cpp` and `quic/codec/QuicReadCodec.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Spec.HeaderProtection

/-!
# mvfst model: header protection

Transcribed from mvfst `quic/codec/PacketNumberCipher.cpp` (`cipherHeader`,
`decipherHeader` and the long and short wrappers), the masks of `quic/codec/Types.h`,
`parsePacketNumberLength` of `quic/codec/Decode.cpp`, and the header form dispatch and
sample extraction of `quic/codec/QuicReadCodec.cpp`. The
mask comes from the opaque `PacketNumberCipher::mask(sample)`, a 16-byte array of which the
code reads the first 5 bytes, and the send path passes `pnLength` writable packet number
bytes. On shorter lists the Lean functions are
total (a missing byte reads as 0 or is left out) where the C++ would index past the range;
the relation theorems hold for all lists, but only well-formed inputs reflect the source.
Only the range check of `decipherHeader` is modeled as `Abort`; errors from computing the
mask are outside this model.
-/

namespace Quic9002.Mvfst

/-- `MVCHECK` failure (glog `CHECK` / folly `XCHECK`): the process aborts. -/
inductive Abort where
  | checkFailed
  deriving DecidableEq, Repr

/-- `LongHeader::kTypeBitsMask` (Types.h). -/
def LongHeader.kTypeBitsMask : UInt8 := 0x0F
/-- `ShortHeader::kTypeBitsMask` (Types.h). -/
def ShortHeader.kTypeBitsMask : UInt8 := 0x1F
/-- `kHeaderFormMask` (Types.h). -/
def kHeaderFormMask : UInt8 := 0x80
/-- `kMaxPacketNumEncodingSize` (Types.h). -/
def kMaxPacketNumEncodingSize : Nat := 4

/-- `parsePacketNumberLength(initialByte)` (Decode.cpp): `(initialByte & kPacketNumLenMask) +
1` with `kPacketNumLenMask = 0x03`. -/
def parsePacketNumberLength (initialByte : UInt8) : Nat := (initialByte &&& 0x03).toNat + 1

/-- `PacketNumberCipher::decipherHeader`: `MVCHECK_EQ(packetNumberBytes.size(),
kMaxPacketNumEncodingSize)`, unmask the first byte, then XOR `packetNumLength` bytes with
`headerMask[i + 1]`. -/
def decipherHeader (headerMask : List UInt8) (initialByte : UInt8)
    (packetNumberBytes : List UInt8) (initialByteMask : UInt8) : Except Abort (UInt8 × List UInt8) :=
  if packetNumberBytes.length = kMaxPacketNumEncodingSize then
    let b := initialByte ^^^ (headerMask.headD 0 &&& initialByteMask)
    .ok (b, xorPrefix (parsePacketNumberLength b) packetNumberBytes (headerMask.drop 1))
  else .error .checkFailed

/-- `PacketNumberCipher::cipherHeader`: `packetNumLength` from the unprotected first byte,
then the same XORs. -/
def cipherHeader (headerMask : List UInt8) (initialByte : UInt8)
    (packetNumberBytes : List UInt8) (initialByteMask : UInt8) : UInt8 × List UInt8 :=
  let packetNumLength := parsePacketNumberLength initialByte
  (initialByte ^^^ (headerMask.headD 0 &&& initialByteMask),
   xorPrefix packetNumLength packetNumberBytes (headerMask.drop 1))

/-- `getHeaderForm` (Types.cpp) as `QuicReadCodec::parsePacket` uses it. -/
def isLongHeaderForm (initialByte : UInt8) : Bool := !decide (initialByte &&& kHeaderFormMask = 0)

/-- Receive path: `parsePacket` routes long headers to `parseLongHeaderPacket`
(`decryptLongHeader`) and short headers to `tryParseShortHeaderPacket`
(`decryptShortHeader`); the 4-byte range starts at the packet number offset. -/
def removeHeaderProtection (headerMask : List UInt8) (initialByte : UInt8)
    (packetNumberBytes : List UInt8) : Except Abort (UInt8 × List UInt8) :=
  if isLongHeaderForm initialByte then
    decipherHeader headerMask initialByte packetNumberBytes LongHeader.kTypeBitsMask
  else
    decipherHeader headerMask initialByte packetNumberBytes ShortHeader.kTypeBitsMask

/-- Send path: `encryptLongHeader` / `encryptShortHeader` for the packet's header form. -/
def applyHeaderProtection (headerMask : List UInt8) (initialByte : UInt8)
    (packetNumberBytes : List UInt8) : UInt8 × List UInt8 :=
  if isLongHeaderForm initialByte then
    cipherHeader headerMask initialByte packetNumberBytes LongHeader.kTypeBitsMask
  else
    cipherHeader headerMask initialByte packetNumberBytes ShortHeader.kTypeBitsMask

/-- `parseLongHeaderPacket`: within the packet (already cut to `packetNumberOffset +
packetLength` bytes), `canAdvance(kMaxPacketNumEncodingSize)`, skip it, then `tryPull` 16
bytes; a failed check drops the packet. -/
def longHeaderSample (packet : List UInt8) (packetNumberOffset : Nat) : Option (List UInt8) :=
  let rest := packet.drop packetNumberOffset
  if rest.length < kMaxPacketNumEncodingSize then none
  else
    let afterPn := rest.drop kMaxPacketNumEncodingSize
    if afterPn.length < 16 then none else some (afterPn.take 16)

/-- `tryParseShortHeaderPacket`: `packetNumberOffset = 1 + dstConnIdSize`, `sampleOffset =
packetNumberOffset + kMaxPacketNumEncodingSize`; drop when the datagram is shorter than
`sampleOffset + 16`. -/
def shortHeaderSample (data : List UInt8) (dstConnIdSize : Nat) : Option (List UInt8) :=
  let sampleOffset := 1 + dstConnIdSize + kMaxPacketNumEncodingSize
  if data.length < sampleOffset + 16 then none else some ((data.drop sampleOffset).take 16)

end Quic9002.Mvfst
