/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/HTTP2Framer.cpp` from Proxygen (https://github.com/meta/proxygen), commit `d195bf2e25f7149e9b63a549a395013b1abe180c`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Integer

/-!
# HTTP/2 frame header and frame size (RFC 9113 §4.1, §4.2, §6.5.2)

`Spec.frameHeader` reads the §4.1 fields, ignoring the reserved bit. `Model.parseFrameHeader`
transcribes `http2::parseFrameHeader` and `parseUint31` with their `uint32_t` masks and shifts;
folly's big-endian `Cursor::readBE<uint32_t>()` is abstracted as `readBE32`.
-/

set_option autoImplicit false

namespace ProxygenH2

/-- The RFC 9113 §7 error codes the modeled paths return (ErrorCode.h). -/
inductive ErrorCode where
  | noError
  | protocolError
  | flowControlError
  | frameSizeError
  | compressionError
  | enhanceYourCalm
  deriving DecidableEq, Repr

/-- §4.1 frame header fields. -/
structure FrameHeader where
  /-- Length: the payload length in octets (24 bits). -/
  length : Nat
  /-- Type. -/
  type : UInt8
  /-- Flags. -/
  flags : UInt8
  /-- Stream Identifier (31 bits). -/
  stream : Nat
  deriving DecidableEq, Repr

namespace Spec

/-- §4.1: Length (24), Type (8), Flags (8), Reserved (1, ignored on receipt), Stream (31). -/
def frameHeader (b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt8) : FrameHeader :=
  ⟨b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat, b3, b4,
    b5.toNat % 128 * 2 ^ 24 + b6.toNat * 2 ^ 16 + b7.toNat * 2 ^ 8 + b8.toNat⟩

/-- §6.5.2: SETTINGS_MAX_FRAME_SIZE must be in [2^14, 2^24 - 1], else PROTOCOL_ERROR. -/
def maxFrameSizeValid (v : Nat) : Bool := 2 ^ 14 ≤ v && v ≤ 2 ^ 24 - 1

end Spec

namespace Model

/-- `Cursor::readBE<uint32_t>()` of four octets. -/
def readBE32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 + b3.toNat)

/-- Proxygen's `http2::FrameHeader` (HTTP2Framer.h:61-67). -/
structure Header32 where
  /-- The payload length. -/
  length : UInt32
  /-- The frame type. -/
  type : UInt8
  /-- The flags. -/
  flags : UInt8
  /-- The stream identifier. -/
  stream : UInt32
  deriving DecidableEq, Repr

/-- `parseFrameHeader` (HTTP2Framer.cpp:246-258) with `kLengthMask` and `parseUint31`'s
`kUint31Mask` (lines 27-28, 152-155). -/
def parseFrameHeader (b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt8) : Header32 :=
  ⟨(0x00ffffff : UInt32) &&& (readBE32 b0 b1 b2 b3 >>> 8), (readBE32 b0 b1 b2 b3 &&& 0xff).toUInt8, b4,
    (0x7fffffff : UInt32) &&& readBE32 b5 b6 b7 b8⟩

/-- `SettingsId::MAX_FRAME_SIZE` validation in `handleSettings` (HTTP2Codec.cpp:812-822). -/
def checkMaxFrameSize (v : UInt32) : ErrorCode :=
  if v < 16384 ∨ v > 16777215 then .protocolError else .noError

end Model

/-- Proxygen's frame header parse is the §4.1 decoding for every 9-octet header. -/
theorem parseFrameHeader_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt8) :
    (Model.parseFrameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).length.toNat =
      (Spec.frameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).length ∧
    (Model.parseFrameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).type =
      (Spec.frameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).type ∧
    (Model.parseFrameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).flags =
      (Spec.frameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).flags ∧
    (Model.parseFrameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).stream.toNat =
      (Spec.frameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).stream := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt; have h8 := b8.toNat_lt
  have r1 : (Model.readBE32 b0 b1 b2 b3).toNat =
      b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 + b3.toNat := by
    rw [Model.readBE32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have r2 : (Model.readBE32 b5 b6 b7 b8).toNat =
      b5.toNat * 2 ^ 24 + b6.toNat * 2 ^ 16 + b7.toNat * 2 ^ 8 + b8.toNat := by
    rw [Model.readBE32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp only [Model.parseFrameHeader, Spec.frameHeader, UInt32.toNat_and, UInt32.toNat_shiftRight, r1]
    rw [Nat.and_comm, show (0x00ffffff : UInt32).toNat = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    simp; omega
  · apply UInt8.toNat_inj.mp
    simp only [Model.parseFrameHeader, Spec.frameHeader, UInt32.toNat_toUInt8, UInt32.toNat_and, r1]
    rw [show (0xff : UInt32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [Model.parseFrameHeader, Spec.frameHeader, UInt32.toNat_and, r2]
    rw [Nat.and_comm, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- SETTINGS_MAX_FRAME_SIZE validation is exactly the §6.5.2 range. -/
theorem checkMaxFrameSize_iff (v : UInt32) :
    Model.checkMaxFrameSize v = .protocolError ↔ Spec.maxFrameSizeValid v.toNat = false := by
  unfold Model.checkMaxFrameSize Spec.maxFrameSizeValid
  split <;> rename_i h <;>
    simp only [GT.gt, UInt32.lt_iff_toNat_lt, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢ <;>
    simp at h ⊢ <;> omega

end ProxygenH2
