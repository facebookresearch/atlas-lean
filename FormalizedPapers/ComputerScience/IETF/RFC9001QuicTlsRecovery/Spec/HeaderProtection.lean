/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Bytes

/-!
# Spec: header protection

RFC 9001 §5.4.1 (Figure 6) and §5.4.2. The mask is the output of the opaque header
protection function (AES-ECB or ChaCha20, §5.4.3-5.4.4); its first five bytes are used.
-/

namespace Quic9002.Spec

/-- Header Form bit of the first byte (RFC 9000 §17.2, §17.3). -/
def isLongHeader (firstByte : UInt8) : Bool := decide (firstByte &&& 0x80 = 0x80)

/-- RFC 9001 §5.4.1: four low bits of the first byte are protected in long headers, five in
short headers. -/
def firstByteMaskBits (firstByte : UInt8) : UInt8 :=
  if isLongHeader firstByte then 0x0f else 0x1f

/-- `pn_length = (packet[0] & 0x03) + 1`. -/
def pnLength (firstByte : UInt8) : Nat := (firstByte &&& 0x03).toNat + 1

/-- Figure 6, applying protection: `pn_length` comes from the unprotected first byte, then
`packet[0] ^= mask[0] & bits` and the packet number bytes are XORed with `mask[1..]`. -/
def applyHeaderProtection (mask : List UInt8) (firstByte : UInt8) (pn : List UInt8) :
    UInt8 × List UInt8 :=
  (firstByte ^^^ (mask.headD 0 &&& firstByteMaskBits firstByte),
   xorPrefix (pnLength firstByte) pn (mask.drop 1))

/-- Removing protection differs "only ... in the order in which the packet number length
(pn_length) is determined": the first byte is unmasked first. -/
def removeHeaderProtection (mask : List UInt8) (firstByte : UInt8) (pn : List UInt8) :
    UInt8 × List UInt8 :=
  let b := firstByte ^^^ (mask.headD 0 &&& firstByteMaskBits firstByte)
  (b, xorPrefix (pnLength b) pn (mask.drop 1))

/-- RFC 9001 §5.4.2: `sample_offset = pn_offset + 4`. -/
def sampleOffset (pnOffset : Nat) : Nat := pnOffset + 4

/-- §5.4.2: the 16-byte sample, or `none` for a packet too short to contain it ("An
endpoint MUST discard packets that are not long enough to contain a complete sample"). -/
def sample (packet : List UInt8) (pnOffset : Nat) : Option (List UInt8) :=
  if sampleOffset pnOffset + 16 ≤ packet.length then
    some ((packet.drop (sampleOffset pnOffset)).take 16)
  else none

theorem firstByteMaskBits_congr {x y : UInt8} (h : x &&& 0x80 = y &&& 0x80) :
    firstByteMaskBits x = firstByteMaskBits y := by
  unfold firstByteMaskBits isLongHeader; rw [h]

/-- Masking never changes the header form bit, so both directions pick the same bits. -/
theorem firstByteMaskBits_protected (mask : List UInt8) (b : UInt8) :
    firstByteMaskBits (b ^^^ (mask.headD 0 &&& firstByteMaskBits b)) = firstByteMaskBits b := by
  have hM : firstByteMaskBits b &&& 0x80 = 0 := by
    unfold firstByteMaskBits; split <;> decide
  exact firstByteMaskBits_congr (headerForm_xor_mask b _ _ hM)

/-- Removing protection undoes applying it, for every mask, first byte and packet number. -/
theorem remove_apply (mask : List UInt8) (b : UInt8) (pn : List UInt8) :
    removeHeaderProtection mask (applyHeaderProtection mask b pn).1
      (applyHeaderProtection mask b pn).2 = (b, pn) := by
  simp only [removeHeaderProtection, applyHeaderProtection, firstByteMaskBits_protected,
    UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero, xorPrefix_xorPrefix]

end Quic9002.Spec
