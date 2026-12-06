/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/structuredheaders/StructuredFieldsEncoder.cpp` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Serialize
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Model

/-!
# Model: Proxygen `StructuredFieldsEncoder` (RFC 9651)

Transcription of `proxygen/lib/http/structuredheaders/StructuredFieldsEncoder.cpp`. The encoder
appends to `output_` and returns an `EncodeError`; an `Enc` result is the octets one call appends
(equal to `get()` for a freshly constructed encoder). On an error the C++
leaves the partial output in place (callers must check the code); the model returns only the
error. A Proxygen `BareItem`
of type `NONE` (the default-constructed state) is `none` in `appendBareItem`, which returns
`ENCODING_NULL_ITEM`; the typed factories make `ITEM_TYPE_MISMATCH` unreachable. Items,
Parameters, Lists and Dictionaries carry the specification's `BareItem`, so the structure
encoders, and the relation theorems about them, cover the source objects in which no bare item
is `NONE` (`appendBareItem_none` is the `NONE` branch). The model's `Params` and `Dict` are lists,
which can repeat a key; Proxygen's `Parameters` and `Dictionary` cannot, since their entries are
private and `set` overwrites an existing key (`StructuredFields.h:115-162, 182-233`), so the
relation theorems assume unique keys (`Dict.UniqueKeys`, `SFList.UniqueKeys`, `Item.UniqueKeys`).
Abstractions:
`folly::toAppend` of an integer is its base-10 text (`Spec.natDigits` with a `-` sign);
`folly::base64Encode` is RFC 4648 Section 4 with padding (`b64Encode`).
-/

namespace StructuredFields.Proxygen.Rfc9651Enc

open StructuredFields.Spec (natDigits)

/-- `StructuredFields.h:245-254`. -/
inductive EncodeError where
  | badKey
  | badString
  | badToken
  | badNumber
  | badDisplayString
  | itemTypeMismatch
  | encodingNullItem
  deriving DecidableEq, Repr

/-- Encoder output, or the `EncodeError`. -/
abbrev Enc := Except EncodeError Bytes

/-- `kMaxInteger`. -/
def kMaxInteger : Int := 999999999999999
/-- The largest Decimal magnitude, in thousandths. -/
def kMaxDecimalMagnitude : Nat := 999999999999999

/-- `isValidKey`. -/
def isValidKey (k : Key) : Bool :=
  match k with
  | c :: _ => (Rfc9651.isLcAlpha c || c == 0x2a) && k.all Rfc9651.isKeyChar
  | [] => false

/-- `folly::toAppend(int64_t)`. -/
def toAppendInt (v : Int) : Bytes := (if v < 0 then [0x2d] else []) ++ natDigits v.natAbs

/-- `appendKey`. -/
def appendKey (k : Key) : Enc := if !isValidKey k then .error .badKey else .ok k

/-- `appendInteger`. -/
def appendInteger (v : Int) : Enc :=
  if v < -kMaxInteger || v > kMaxInteger then .error .badNumber else .ok (toAppendInt v)

/-- `appendDecimal` (`StructuredFieldsEncoder.cpp:308-337`); `magnitude` is `natAbs`. -/
def appendDecimal (t : Int) : Enc :=
  let absValue := t.natAbs
  if absValue > kMaxDecimalMagnitude then .error .badNumber
  else
    let pre := (if t < 0 then [0x2d] else []) ++ natDigits (absValue / 1000) ++ [0x2e]
    let fractional := absValue % 1000
    if fractional == 0 then .ok (pre ++ [0x30])
    else
      let digits : Bytes := [(fractional / 100).toUInt8 + 0x30,
        (fractional / 10 % 10).toUInt8 + 0x30, (fractional % 10).toUInt8 + 0x30]
      let count :=
        if digits.getD 2 0 != 0x30 then 3 else if digits.getD 1 0 != 0x30 then 2 else 1
      .ok (pre ++ digits.take count)

/-- `appendString` (`:339-352`): `c < 0x20` on a signed `char` also rejects octets 0x80-0xff. -/
def appendString (s : Bytes) : Enc :=
  if s.any (fun c => c < 0x20 || c == 0x7f || c > 0x7f) then .error .badString
  else .ok ([0x22] ++
    s.flatMap (fun (c : UInt8) => if c == 0x22 || c == 0x5c then [(0x5c : UInt8), c] else [c]) ++ [0x22])

/-- `appendToken`. -/
def appendToken (t : Bytes) : Enc :=
  match t with
  | c :: _ =>
    if !Rfc9651.isAlpha c && c != 0x2a then .error .badToken
    else if t.all (fun d => Rfc9651.isTchar d || d == 0x3a || d == 0x2f) then .ok t
    else .error .badToken
  | [] => .error .badToken

/-- `appendByteSequence`. -/
def appendByteSequence (b : Bytes) : Enc := .ok ([0x3a] ++ b64Encode b ++ [0x3a])

/-- `kLowerHex`: the lowercase hexadecimal digit of a 4-bit value. -/
def kLowerHex (v : UInt8) : UInt8 := (octets "0123456789abcdef").getD v.toNat 0

/-- `appendDisplayString`. -/
def appendDisplayString (u : Bytes) : Enc :=
  if !Rfc9651.isValidUtf8 u then .error .badDisplayString
  else
.ok (([0x25, 0x22] : Bytes) ++
      u.flatMap (fun (c : UInt8) =>
        if c == 0x25 || c == 0x22 || c ≤ 0x1f || c ≥ 0x7f then
          [(0x25 : UInt8), kLowerHex (c >>> 4), kLowerHex (c &&& 0x0f)]
        else [c]) ++ [0x22])

/-- `appendBareItem` (`:238-298`); `none` is `Type::NONE`. -/
def appendBareItem : Option BareItem → Enc
  | none => .error .encodingNullItem
  | some (.integer v) => appendInteger v
  | some (.decimal t) => appendDecimal t
  | some (.string s) => appendString s
  | some (.token t) => appendToken t
  | some (.byteSeq b) => appendByteSequence b
  | some (.boolean b) => .ok (if b then [0x3f, 0x31] else [0x3f, 0x30])
  | some (.date v) =>
    if v < -kMaxInteger || v > kMaxInteger then .error .badNumber else .ok ([0x40] ++ toAppendInt v)
  | some (.displayString u) => appendDisplayString u

/-- Whether a Bare Item is Boolean true. -/
def isTrueBoolean (b : BareItem) : Bool := b == .boolean true

/-- `appendParameters` (`:210-228`). -/
def appendParameters : Params → Enc
  | [] => .ok []
  | (k, v) :: rest => do
    let key ← appendKey k
    let value ← if isTrueBoolean v then pure [] else (appendBareItem (some v)).map ([0x3d] ++ ·)
    let tail ← appendParameters rest
    pure ([0x3b] ++ key ++ value ++ tail)

/-- `appendItem` (`:201-208`). -/
def appendItem (i : Item) : Enc := do
  let b ← appendBareItem (some i.bare)
  let p ← appendParameters i.params
  pure (b ++ p)

/-- The items of an Inner List, separated by SP. -/
def appendItems : List Item → Enc
  | [] => .ok []
  | [i] => appendItem i
  | i :: rest => do
    let a ← appendItem i
    let b ← appendItems rest
    pure (a ++ [0x20] ++ b)

/-- `appendInnerList` (`:185-199`). -/
def appendInnerList (items : List Item) (ps : Params) : Enc := do
  let body ← appendItems items
  let p ← appendParameters ps
  pure ([0x28] ++ body ++ [0x29] ++ p)

/-- `appendListMember`. -/
def appendListMember : Member → Enc
  | .item i => appendItem i
  | .inner items ps => appendInnerList items ps

/-- `encodeList` (`:132-144`). -/
def encodeList : SFList → Enc
  | [] => .ok []
  | [m] => appendListMember m
  | m :: rest => do
    let a ← appendListMember m
    let b ← encodeList rest
    pure (a ++ [0x2c, 0x20] ++ b)

/-- One member of `encodeDictionary`. -/
def encodeDictMember (k : Key) (m : Member) : Enc := do
  let key ← appendKey k
  match m with
  | .item i =>
    if isTrueBoolean i.bare then (appendParameters i.params).map (key ++ ·)
    else (appendListMember m).map (fun v => key ++ [0x3d] ++ v)
  | .inner _ _ => (appendListMember m).map (fun v => key ++ [0x3d] ++ v)

/-- `encodeDictionary` (`:146-171`). -/
def encodeDictionary : Dict → Enc
  | [] => .ok []
  | [(k, m)] => encodeDictMember k m
  | (k, m) :: rest => do
    let a ← encodeDictMember k m
    let b ← encodeDictionary rest
    pure (a ++ [0x2c, 0x20] ++ b)

end StructuredFields.Proxygen.Rfc9651Enc
