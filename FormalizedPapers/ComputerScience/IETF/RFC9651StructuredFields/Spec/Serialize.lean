/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Base64
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Utf8

/-!
# Serializing Structured Fields (RFC 9651 Section 4.1)

Each function returns `none` for "fail serialization". Decimals are thousandths, so the rounding
step of Section 4.1.5 (step 2) never applies to values of this model; the integer-component
bound (step 3) is `|thousandths| ≤ 999,999,999,999,999`. Sections 4.1.1.2 and 4.1.2 take ordered
maps, whose keys are unique (`KeysUnique`, `Dict.UniqueKeys`); on a list with a repeated key, which
is not an RFC 9651 value, `serParams` and `serDict` write every entry and the result does not parse
back to it (`repeated_key_example`). Other invalid values (an Integer out of range, a malformed key
or Token) fail serialization, as Section 4.1 specifies.
-/

namespace StructuredFields.Spec

/-- The largest Integer magnitude (Section 3.3.1). -/
def maxInteger : Int := 999999999999999

/-- Base-10 digits of a natural number (no sign, no leading zeros; `0` is `"0"`). -/
def natDigits (n : Nat) : Bytes := (Nat.toDigits 10 n).map (fun c => c.toNat.toUInt8)

/-- Section 4.1.4, Serializing an Integer. -/
def serInteger (v : Int) : Option Bytes :=
  if v < -maxInteger || v > maxInteger then none
  else some ((if v < 0 then [0x2d] else []) ++ natDigits v.natAbs)

/-- Section 4.1.5, Serializing a Decimal (value `t / 1000`). -/
def serDecimal (t : Int) : Option Bytes :=
  if t.natAbs > 999999999999999 then none
  else
    let frac := t.natAbs % 1000
    let fracDigits : Bytes :=
      if frac == 0 then [0x30]
      else
        let ds : Bytes := [(frac / 100).toUInt8 + 0x30, (frac / 10 % 10).toUInt8 + 0x30,
          (frac % 10).toUInt8 + 0x30]
        (ds.reverse.dropWhile (· == 0x30)).reverse
    some ((if t < 0 then [0x2d] else []) ++ natDigits (t.natAbs / 1000) ++ [0x2e] ++ fracDigits)

/-- Section 4.1.6, Serializing a String. -/
def serString (s : Bytes) : Option Bytes :=
  if s.any isNonPrintable then none
  else some ([0x22] ++
    s.flatMap (fun (c : UInt8) => if c == 0x5c || c == 0x22 then [(0x5c : UInt8), c] else [c]) ++ [0x22])

/-- Section 4.1.7, Serializing a Token. -/
def serToken (t : Bytes) : Option Bytes :=
  match t with
  | c :: _ => if (isAlpha c || c == 0x2a) && t.all isTokenChar then some t else none
  | [] => none

/-- Section 4.1.8, Serializing a Byte Sequence. -/
def serByteSeq (b : Bytes) : Bytes := [0x3a] ++ b64Encode b ++ [0x3a]

/-- The lowercase hexadecimal digit of a 4-bit value. -/
def lowerHexDigit (v : UInt8) : UInt8 := if v < 10 then v + 0x30 else v - 10 + 0x61

/-- Section 4.1.11, Serializing a Display String (input: its UTF-8 octets). -/
def serDisplayString (u : Bytes) : Option Bytes :=
  if !utf8Valid u then none
  else
    some (([0x25, 0x22] : Bytes) ++
      u.flatMap (fun (c : UInt8) =>
        if c == 0x25 || c == 0x22 || c ≤ 0x1f || c ≥ 0x7f then
          [(0x25 : UInt8), lowerHexDigit (c >>> 4), lowerHexDigit (c &&& 0x0f)]
        else [c]) ++ [0x22])

/-- Section 4.1.3.1, Serializing a Bare Item. -/
def serBareItem (p : Profile) : BareItem → Option Bytes
  | .integer v => serInteger v
  | .decimal t => serDecimal t
  | .string s => serString s
  | .token t => serToken t
  | .byteSeq b => some (serByteSeq b)
  | .boolean b => some (if b then [0x3f, 0x31] else [0x3f, 0x30])
  | .date v => if p == .rfc9651 then (serInteger v).map ([0x40] ++ ·) else none
  | .displayString u => if p == .rfc9651 then serDisplayString u else none

/-- Section 4.1.1.3, Serializing a Key. -/
def serKey (k : Key) : Option Bytes :=
  match k with
  | c :: _ => if (isLcAlpha c || c == 0x2a) && k.all isKeyChar then some k else none
  | [] => none

/-- Section 4.1.1.2, Serializing Parameters. -/
def serParams (p : Profile) : Params → Option Bytes
  | [] => some []
  | (k, v) :: rest => do
    let key ← serKey k
    let value ← if v == .boolean true then some [] else (serBareItem p v).map ([0x3d] ++ ·)
    let tail ← serParams p rest
    pure ([0x3b] ++ key ++ value ++ tail)

/-- Section 4.1.3, Serializing an Item. -/
def serItem (p : Profile) (i : Item) : Option Bytes := do
  let b ← serBareItem p i.bare
  let ps ← serParams p i.params
  pure (b ++ ps)

/-- Items of an inner list, separated by single SP (Section 4.1.1.1 step 2). -/
def serItems (p : Profile) : List Item → Option Bytes
  | [] => some []
  | [i] => serItem p i
  | i :: rest => do
    let a ← serItem p i
    let b ← serItems p rest
    pure (a ++ [0x20] ++ b)

/-- Section 4.1.1.1, Serializing an Inner List. -/
def serInnerList (p : Profile) (items : List Item) (ps : Params) : Option Bytes := do
  let body ← serItems p items
  let params ← serParams p ps
  pure ([0x28] ++ body ++ [0x29] ++ params)

/-- Serializing a List or Dictionary member: an Item or an Inner List. -/
def serMember (p : Profile) : Member → Option Bytes
  | .item i => serItem p i
  | .inner items ps => serInnerList p items ps

/-- Section 4.1.1, Serializing a List. -/
def serList (p : Profile) : SFList → Option Bytes
  | [] => some []
  | [m] => serMember p m
  | m :: rest => do
    let a ← serMember p m
    let b ← serList p rest
    pure (a ++ [0x2c, 0x20] ++ b)

/-- Section 4.1.2 step 2.1-2.3 for one member. -/
def serDictMember (p : Profile) (k : Key) (m : Member) : Option Bytes := do
  let key ← serKey k
  match m with
  | .item ⟨.boolean true, ps⟩ => (serParams p ps).map (key ++ ·)
  | _ => (serMember p m).map (fun v => key ++ [0x3d] ++ v)

/-- Section 4.1.2, Serializing a Dictionary. -/
def serDict (p : Profile) : Dict → Option Bytes
  | [] => some []
  | [(k, m)] => serDictMember p k m
  | (k, m) :: rest => do
    let a ← serDictMember p k m
    let b ← serDict p rest
    pure (a ++ [0x2c, 0x20] ++ b)

/-- What Section 4.1 produces for a field: no field at all, or a field value. -/
inductive FieldOut where
  /-- Step 1: an empty List or Dictionary is not serialized; the field is omitted. -/
  | omit
  | value (b : Bytes)
  deriving DecidableEq, Repr

/-- Section 4.1 for a List field; `none` is a serialization failure. -/
def serializeListField (p : Profile) (l : SFList) : Option FieldOut :=
  if l.isEmpty then some .omit else (serList p l).map .value

/-- Section 4.1 for a Dictionary field. -/
def serializeDictField (p : Profile) (d : Dict) : Option FieldOut :=
  if d.isEmpty then some .omit else (serDict p d).map .value

/-- Section 4.1 for an Item field. -/
def serializeItemField (p : Profile) (i : Item) : Option FieldOut :=
  (serItem p i).map .value

end StructuredFields.Spec
