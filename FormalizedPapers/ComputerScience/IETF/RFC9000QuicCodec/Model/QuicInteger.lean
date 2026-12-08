/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/codec/QuicInteger.h` and `quic/codec/QuicInteger.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

/-!
# mvfst `QuicInteger` (model)

Transcribed from `quic/codec/QuicInteger.h` and `QuicInteger.cpp` at mvfst commit
`89cc37426bba` (full commit in the credit block above).

Abstractions: a `ContiguousReadCursor` is the list of its unread bytes; the
encoder's `BufOp` is `writeBE`, as at every codec call site; a failed `MVCHECK`
(glog `CHECK`, fatal in every build mode) is `Abort.checkFailed`.
-/

namespace Quic.Mvfst

/-- The `TransportErrorCode` values this package needs (RFC 9000 §20.1 codes 0x01, 0x07). -/
inductive TransportErrorCode where
  | INTERNAL_ERROR
  | FRAME_ENCODING_ERROR
  deriving DecidableEq, Repr

/-- A failed `MVCHECK`: the process aborts. -/
inductive Abort where
  | checkFailed
  deriving DecidableEq, Repr

universe u v

/-- Decidable equality on `Except`, for `decide` in proofs and kernel-checked examples. It is not a
global instance; a module that needs it enables it with `attribute [local instance]`. -/
@[instance_reducible]
def decEqExcept {ε : Type u} {α : Type v} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

attribute [local instance] decEqExcept

/-- `kOneByteLimit`: 2^6 - 1, the largest value with a 1-byte encoding (RFC 9000 §16). -/
def kOneByteLimit : UInt64 := 0x3F
/-- `kTwoByteLimit`: 2^14 - 1, the largest value with a 2-byte encoding. -/
def kTwoByteLimit : UInt64 := 0x3FFF
/-- `kFourByteLimit`: 2^30 - 1, the largest value with a 4-byte encoding. -/
def kFourByteLimit : UInt64 := 0x3FFFFFFF
/-- `kEightByteLimit`: 2^62 - 1, the largest value with an 8-byte encoding. -/
def kEightByteLimit : UInt64 := 0x3FFFFFFFFFFFFFFF

/-- `writeBE` of a fixed-width unsigned integer: its bytes, most significant first. -/
def writeBE16 (x : UInt16) : List UInt8 := [(x >>> 8).toUInt8, x.toUInt8]
/-- `writeBE` of a `uint32_t`: its four bytes, most significant first. -/
def writeBE32 (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]
/-- `writeBE` of a `uint64_t`: its eight bytes, most significant first. -/
def writeBE64 (x : UInt64) : List UInt8 :=
  [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
    (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-! Each helper returns `sizeof(modified)` and the bytes `bufop(modified)` writes. -/

/-- The 1-byte form: size 1 and the low byte of `value` (prefix `00` when
`value ≤ kOneByteLimit`). -/
def encodeOneByte (value : UInt64) : Nat × List UInt8 := (1, [value.toUInt8])
/-- The 2-byte form: size 2 and the low 16 bits of `value` OR `0x4000` (prefix `01`),
big-endian. -/
def encodeTwoBytes (value : UInt64) : Nat × List UInt8 :=
  (2, writeBE16 (value.toUInt16 ||| 0x4000))
/-- The 4-byte form: size 4 and the low 32 bits of `value` OR `0x80000000` (prefix `10`),
big-endian. -/
def encodeFourBytes (value : UInt64) : Nat × List UInt8 :=
  (4, writeBE32 (value.toUInt32 ||| 0x80000000))
/-- The 8-byte form: size 8 and `value` OR `0xC000000000000000` (prefix `11`), big-endian. -/
def encodeEightBytes (value : UInt64) : Nat × List UInt8 :=
  (8, writeBE64 (value ||| 0xC000000000000000))

/-- `encodeQuicInteger(value, bufop)`: the shortest encoding, or `INTERNAL_ERROR`. -/
def encodeQuicInteger (value : UInt64) : Except TransportErrorCode (Nat × List UInt8) :=
  if value ≤ kOneByteLimit then .ok (encodeOneByte value)
  else if value ≤ kTwoByteLimit then .ok (encodeTwoBytes value)
  else if value ≤ kFourByteLimit then .ok (encodeFourBytes value)
  else if value ≤ kEightByteLimit then .ok (encodeEightBytes value)
  else .error .INTERNAL_ERROR

/-- `encodeQuicInteger(value, bufop, outputSize)`: a caller-chosen length. The `MVCHECK`
on the value's range aborts; an unsupported size returns `INTERNAL_ERROR`. -/
def encodeQuicIntegerSized (value : UInt64) (outputSize : Int) :
    Except Abort (Except TransportErrorCode (Nat × List UInt8)) :=
  match outputSize with
  | 1 => if value ≤ kOneByteLimit then .ok (.ok (encodeOneByte value)) else .error .checkFailed
  | 2 => if value ≤ kTwoByteLimit then .ok (.ok (encodeTwoBytes value)) else .error .checkFailed
  | 4 => if value ≤ kFourByteLimit then .ok (.ok (encodeFourBytes value)) else .error .checkFailed
  | 8 => if value ≤ kEightByteLimit then .ok (.ok (encodeEightBytes value))
         else .error .checkFailed
  | _ => .ok (.error .INTERNAL_ERROR)

/-- `getQuicIntegerSize(value)`. -/
def getQuicIntegerSize (value : UInt64) : Except TransportErrorCode Nat :=
  if value ≤ kOneByteLimit then .ok 1
  else if value ≤ kTwoByteLimit then .ok 2
  else if value ≤ kFourByteLimit then .ok 4
  else if value ≤ kEightByteLimit then .ok 8
  else .error .INTERNAL_ERROR

/-- `decodeQuicIntegerLength(firstByte)`: `1 << ((firstByte >> 6) & 0x03)`. -/
def decodeQuicIntegerLength (firstByte : UInt8) : UInt8 :=
  (1 : UInt8) <<< ((firstByte >>> 6) &&& 0x03)

/-- `cursor.tryPull(&result, n)` into a zeroed `uint64_t`, then `folly::Endian::big`:
the `n ≤ 8` pulled bytes become the most significant bytes of the word. -/
def loadBigEndian (bytes : List UInt8) : UInt64 :=
  UInt64.ofNat (bytes.foldl (fun acc b => acc * 256 + b.toNat) 0 * 2 ^ (8 * (8 - bytes.length)))

/-- `decodeQuicInteger(cursor, atMost)`: the value, the bytes read and the advanced
cursor. `none` leaves the cursor where it was. -/
def decodeQuicInteger (cursor : List UInt8) (atMost : UInt64 := 8) :
    Option ((UInt64 × Nat) × List UInt8) :=
  if atMost = 0 ∨ cursor.length < 1 then none
  else
    let firstByte := cursor.headD 0
    let varintType : UInt8 := (firstByte >>> 6) &&& 0x03
    let bytesExpected : UInt8 := 1 <<< varintType
    if varintType = 0 then some (((firstByte &&& 0x3f).toUInt64, 1), cursor.drop 1)
    else if cursor.length < bytesExpected.toNat ∨ atMost < bytesExpected.toUInt64 then none
    else
      let result := loadBigEndian (cursor.take bytesExpected.toNat)
      let msbMask : UInt64 := ~~~((0b11 : UInt64) <<< 62)
      let result := result &&& msbMask
      let result := result >>> ((8 - bytesExpected.toNat) <<< 3).toUInt64
      some ((result, bytesExpected.toNat), cursor.drop bytesExpected.toNat)

end Quic.Mvfst
