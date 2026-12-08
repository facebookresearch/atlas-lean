/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/codec/PacketNumber.cpp`, `quic/codec/Decode.cpp` and `quic/state/QuicStateFunctions.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# mvfst packet number encoding and decoding (model)

Transcribed from `quic/codec/PacketNumber.cpp`, `parsePacketNumber` in
`quic/codec/Decode.cpp`, and `getPacketNumberEncodingBase` in
`quic/state/QuicStateFunctions.cpp` at mvfst commit `89cc37426bba`.
-/

namespace Quic.Mvfst

/-- `using PacketNum = uint64_t`. -/
abbrev PacketNum := UInt64

/-- `std::bit_width(x)`: 0 for 0, otherwise `1 + floor(log2 x)`. -/
def bitWidth (x : UInt64) : Nat := if x = 0 then 0 else x.toNat.log2 + 1

/-- `PacketNumEncodingResult`: the truncated packet number and its length. -/
structure PacketNumEncodingResult where
  /-- The packet number truncated to `length` bytes. -/
  result : PacketNum
  /-- Packet number length in bytes (`size_t`). -/
  length : Nat
  deriving DecidableEq, Repr

/-- `encodePacketNumber(packetNum, largestAckedPacketNum)`. `DCHECK_NE(lengthInBytes, 8)`
is debug-only and unreachable after the `MVCHECK`. -/
def encodePacketNumber (packetNum largestAckedPacketNum : PacketNum) :
    Except Abort PacketNumEncodingResult :=
  let twiceDistance : PacketNum := (packetNum - largestAckedPacketNum) * 2
  let lengthInBits := bitWidth twiceDistance
  let lengthInBytes := if lengthInBits = 0 then 1 else (lengthInBits + 7) >>> 3
  if lengthInBytes ≤ 4 then
    let mask : UInt64 := ((1 : UInt64) <<< (lengthInBytes * 8).toUInt64) - 1
    .ok ⟨packetNum &&& mask, lengthInBytes⟩
  else .error .checkFailed

/-- `decodePacketNumber(encodedPacketNum, packetNumBytes, expectedNextPacketNum)`. -/
def decodePacketNumber (encodedPacketNum packetNumBytes : UInt64)
    (expectedNextPacketNum : PacketNum) : Except Abort PacketNum :=
  if packetNumBytes ≤ 4 then
    let packetNumBits : UInt64 := 8 * packetNumBytes
    let packetNumWin : PacketNum := 1 <<< packetNumBits
    let packetNumHalfWin := packetNumWin >>> 1
    let mask := packetNumWin - 1
    let candidate := (expectedNextPacketNum &&& ~~~mask) ||| encodedPacketNum
    if expectedNextPacketNum > packetNumHalfWin ∧
        candidate ≤ expectedNextPacketNum - packetNumHalfWin ∧
        candidate < ((1 : UInt64) <<< 62) - packetNumWin then
      .ok (candidate + packetNumWin)
    else if candidate > expectedNextPacketNum + packetNumHalfWin ∧ candidate ≥ packetNumWin then
      .ok (candidate - packetNumWin)
    else .ok candidate
  else .error .checkFailed

/-- `parsePacketNumberLength(initialByte)`: `(initialByte & kPacketNumLenMask) + 1`. -/
def parsePacketNumberLength (initialByte : UInt8) : Nat := (initialByte &&& 0x03).toNat + 1

/-- `parsePacketNumber`: the `packetNumLen` leading bytes, copied into the low end of a
big-endian `uint32_t`, then decoded. The caller supplies 4 bytes (`kMaxPacketNumEncodingSize`). -/
def parsePacketNumber (initialByte : UInt8) (packetNumberRange : List UInt8)
    (expectedNextPacketNum : PacketNum) : Except Abort (PacketNum × Nat) :=
  let packetNumLen := parsePacketNumberLength initialByte
  let bigEncodedPacketNum : UInt32 := UInt32.ofNat
    ((packetNumberRange.take packetNumLen).foldl (fun acc b => acc * 256 + b.toNat) 0)
  (decodePacketNumber bigEncodedPacketNum.toUInt64 packetNumLen.toUInt64
    expectedNextPacketNum).map (·, packetNumLen)

/-- `getPacketNumberEncodingBase`: the base `encodePacketNumber` receives for `packetNum`. -/
def getPacketNumberEncodingBase (largestAckedByPeer : Option PacketNum)
    (reorderingThreshold : UInt32) (packetNum : PacketNum) : PacketNum :=
  let largestAcked := largestAckedByPeer.getD 0
  let reorderingHeadroom : PacketNum := 2 * reorderingThreshold.toUInt64
  if packetNum ≤ reorderingHeadroom then 0
  else min largestAcked (packetNum - reorderingHeadroom)

end Quic.Mvfst
