/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/structuredheaders/StructuredFieldsDecoder.cpp` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Parse

/-!
# Model: Proxygen `StructuredFieldsDecoder` (RFC 9651)

Transcription of `proxygen/lib/http/structuredheaders/StructuredFieldsDecoder.cpp` (the credit block above names the source file and commit). The decoder holds the input and
a cursor `pos_`; here every function takes the remaining input and returns the parsed value with
the remaining input, or the `DecodeError` the C++ returns. The C++ `decodeList`,
`decodeDictionary` and `decodeItem` write into a caller-supplied object (appending list members,
setting dictionary keys and item parameters); the model returns the value that a freshly
constructed object (empty List or Dictionary, default `Item`) holds afterwards; it assumes the
caller constructs one per call. On a failure the C++ object may hold a partial value
(members appended or keys set before the failing check); the model keeps only the error code,
and it assumes the caller discards the object on a non-`OK` result. Abstractions:

* `folly::tryTo<uint64_t>` on a digit string: the decimal value, failing on the empty string or
  on more than 19 digits (every 19-digit value is below 2^64). The decoder only passes 1-15
  digits, so this never fails.
* `folly::base64Decode`: `follyB64Decode`, a transcription of the scalar decoder in
  `folly/detail/base64_detail/Base64Scalar.h`. `base64Decode` dispatches at run time to SIMD or
  SWAR implementations; that they compute the scalar function is an external assumption (folly's
  claim, not proved here).
* `int64_t` arithmetic: every integer the decoder forms is at most 15 digits (magnitude below
  10^15 < 2^63), so `Int` is exact.
* Code points in `isValidUtf8` are `uint32_t` values below 2^21; `Nat` is exact.
* Loops carry fuel `input.length + 1`; each iteration consumes at least one octet. When fuel runs
  out the model returns `UNEXPECTED_END_OF_BUFFER` (unreachable).
-/

namespace StructuredFields.Proxygen.Rfc9651

/-- `StructuredFields.h:235-243`. -/
inductive DecodeError where
  | valueTooLong
  | invalidCharacter
  | undecodeableByteSequence
  | unexpectedEndOfBuffer
  | unparseableNumericType
  | invalidUtf8
  deriving DecidableEq, Repr

/-- A parsed value and the remaining input, or the `DecodeError`. -/
abbrev Res (α : Type) := Except DecodeError (α × Bytes)

/-! ## Character helpers (`StructuredFieldsDecoder.cpp:29-81`) -/

/-- `isLcAlpha`. -/
def isLcAlpha (c : UInt8) : Bool := c ≥ 0x61 && c ≤ 0x7a
/-- `isDigit`. -/
def isDigit (c : UInt8) : Bool := c ≥ 0x30 && c ≤ 0x39
/-- `proxygen/lib/utils/UtilInl.h` `isAlpha`: `((unsigned)(c | 0x20) - 'a') < 26`. -/
def isAlpha (c : UInt8) : Bool := ((c ||| 0x20).toNat + 256 - 0x61) % 256 < 26
/-- `isInvalidAsciiChar`: a control character, or 0x7f and above. -/
def isInvalidAsciiChar (c : UInt8) : Bool := c < 0x20 || c ≥ 0x7f
/-- `isInvalidFieldValueChar`: a control character other than HTAB, or 0x7f and above. -/
def isInvalidFieldValueChar (c : UInt8) : Bool := (c < 0x20 && c != 0x09) || c ≥ 0x7f
/-- `isKeyChar`. -/
def isKeyChar (c : UInt8) : Bool :=
  isLcAlpha c || isDigit c || c == 0x5f || c == 0x2d || c == 0x2e || c == 0x2a
/-- `isTchar`. -/
def isTchar (c : UInt8) : Bool :=
  isAlpha c || isDigit c || c == 0x21 || c == 0x23 || c == 0x24 || c == 0x25 || c == 0x26 ||
  c == 0x27 || c == 0x2a || c == 0x2b || c == 0x2d || c == 0x2e || c == 0x5e || c == 0x5f ||
  c == 0x60 || c == 0x7c || c == 0x7e
/-- `isBase64Char`. -/
def isBase64Char (c : UInt8) : Bool := isAlpha c || isDigit c || c == 0x2b || c == 0x2f || c == 0x3d

/-- `isValidBase64Padding`: no non-`=` character after the first `=`. -/
def isValidBase64Padding : Bytes → Bool → Bool
  | [], _ => true
  | c :: r, seen => if c == 0x3d then isValidBase64Padding r true
    else if seen then false else isValidBase64Padding r seen

/-- `isLowerHex`. -/
def isLowerHex (c : UInt8) : Bool := isDigit c || (c ≥ 0x61 && c ≤ 0x66)
/-- The value of a lowercase hexadecimal digit. -/
def lowerHexValue (c : UInt8) : UInt8 := if isDigit c then c - 0x30 else c - 0x61 + 10

/-- `parseUint64` via `folly::tryTo<uint64_t>` (abstraction stated above). -/
def parseUint64 (digits : Bytes) : Option Nat :=
  if digits.isEmpty || digits.length > 19 then none else some (digitsVal digits)

/-- Rejection test of `isValidUtf8` after the continuation bytes are folded into `cp`. -/
def cpRejected (count cp : Nat) : Bool :=
  (count == 2 && cp < 0x800) || (count == 3 && cp < 0x10000) || (cp ≥ 0xd800 && cp ≤ 0xdfff) ||
    cp > 0x10ffff

/-- A UTF-8 continuation byte: `(b & 0xC0) == 0x80`. -/
def isCont (b : UInt8) : Bool := (b &&& 0xc0) == 0x80

/-- `(cp << 6) | (b & 0x3F)`. -/
def fold6 (cp : Nat) (b : UInt8) : Nat := (cp <<< 6) ||| (b &&& 0x3f).toNat

/-- `isValidUtf8` (`StructuredFieldsDecoder.cpp:93-138`). The index loop is unrolled per
continuation count; a sequence cut short by the end of input fails (`i + count >= size`). -/
def isValidUtf8 : Bytes → Bool
  | [] => true
  | c :: rest =>
    if c ≤ 0x7f then isValidUtf8 rest
    else if c ≥ 0xc2 && c ≤ 0xdf then
      match rest with
      | b1 :: r => isCont b1 && !cpRejected 1 (fold6 (c &&& 0x1f).toNat b1) && isValidUtf8 r
      | [] => false
    else if c ≥ 0xe0 && c ≤ 0xef then
      match rest with
      | b1 :: b2 :: r =>
        isCont b1 && isCont b2 && !cpRejected 2 (fold6 (fold6 (c &&& 0x0f).toNat b1) b2) &&
          isValidUtf8 r
      | _ => false
    else if c ≥ 0xf0 && c ≤ 0xf4 then
      match rest with
      | b1 :: b2 :: b3 :: r =>
        isCont b1 && isCont b2 && isCont b3 &&
          !cpRejected 3 (fold6 (fold6 (fold6 (c &&& 0x07).toNat b1) b2) b3) && isValidUtf8 r
      | _ => false
    else false

/-! ## Cursor helpers (`StructuredFieldsDecoder.cpp:581-634`) -/

/-- `removeSP`: skip leading SP. -/
def removeSP : Bytes → Bytes
  | c :: r => if c == 0x20 then removeSP r else c :: r
  | [] => []

/-- `removeOWS`: skip leading SP and HTAB. -/
def removeOWS : Bytes → Bytes
  | c :: r => if c == 0x20 || c == 0x09 then removeOWS r else c :: r
  | [] => []

/-- `consume(expected)`. -/
def consume (e : UInt8) : Bytes → Option Bytes
  | c :: r => if c == e then some r else none
  | [] => none

/-- `while (!empty() && p(peek())) { push; advance(); }` -/
def takeWhileP (p : UInt8 → Bool) : Bytes → Bytes × Bytes
  | c :: r => if p c then let t := takeWhileP p r; (c :: t.1, t.2) else ([], c :: r)
  | [] => ([], [])

/-- `isAsciiInput`. -/
def isAsciiInput (s : Bytes) : Bool := !s.any isInvalidFieldValueChar

/-! ## folly::base64Decode (scalar transcription) -/

/-- `kBase64DecodeTable`: the RFC 4648 alphabet; everything else (including `=`) is the error
marker `0xff`. -/
def decodeTable (c : UInt8) : UInt8 :=
  if c ≥ 0x41 && c ≤ 0x5a then c - 0x41
  else if c ≥ 0x61 && c ≤ 0x7a then c - 0x61 + 26
  else if c ≥ 0x30 && c ≤ 0x39 then c - 0x30 + 52
  else if c == 0x2b then 62
  else if c == 0x2f then 63
  else 0xff

/-- `decodeMainLoop` over the full quanta before the last one; returns the output and the OR of
all table values. -/
def follyMainLoop : Bytes → Bytes → UInt8 → Bytes × UInt8 × Bytes
  | a :: b :: c :: d :: rest, out, acc =>
    if rest.isEmpty then (out, acc, [a, b, c, d])
    else
      let aaa := decodeTable a
      let bbb := decodeTable b
      let ccc := decodeTable c
      let ddd := decodeTable d
      follyMainLoop rest
        (out ++ [(aaa <<< 2) ||| (bbb >>> 4), (bbb <<< 4) ||| (ccc >>> 2), (ccc <<< 6) ||| ddd])
        (acc ||| aaa ||| bbb ||| ccc ||| ddd)
  | s, out, acc => (out, acc, s)

/-- `base64DecodeTailScalar` on the last quantum. -/
def follyTail (q : Bytes) (out : Bytes) (acc : UInt8) : Bytes × UInt8 :=
  match q with
  | [a, b, c, d] =>
    let aaa := decodeTable a
    let bbb := decodeTable b
    let out := out ++ [(aaa <<< 2) ||| (bbb >>> 4)]
    let acc := acc ||| aaa ||| bbb
    if c == 0x3d && d == 0x3d then (out, if bbb &&& 0xf != 0 then 0xff else acc)
    else
      let ccc := decodeTable c
      let out := out ++ [(bbb <<< 4) ||| (ccc >>> 2)]
      let acc := acc ||| ccc
      if d == 0x3d then (out, if ccc &&& 0x3 != 0 then 0xff else acc)
      else
        let ddd := decodeTable d
        (out ++ [(ccc <<< 6) ||| ddd], acc ||| ddd)
  | _ => (out, 0xff)

/-- `base64DecodeScalar`: empty input succeeds, a length that is not a multiple of four fails,
otherwise success iff the accumulated value is not the error marker. -/
def follyB64Decode (s : Bytes) : Option Bytes :=
  if s.isEmpty then some []
  else if s.length % 4 != 0 then none
  else
    let (out, acc, last) := follyMainLoop s [] 0
    let (out, acc) := follyTail last out acc
    if acc == 0xff then none else some out

/-- `parseByteSequence` after the delimiters: padding check, length check, `=` padding to a
multiple of four, then `folly::base64Decode` (`StructuredFieldsDecoder.cpp:490-505`). -/
def decodeContent (encoded : Bytes) : Option Bytes :=
  if !isValidBase64Padding encoded false then none
  else if encoded.length % 4 == 1 then none
  else follyB64Decode (encoded ++ List.replicate ((4 - encoded.length % 4) % 4) 0x3d)

/-! ## Parsers -/

/-- `parseKey` (`:343-354`). -/
def parseKey (s : Bytes) : Res Key :=
  match s with
  | c :: _ => if !isLcAlpha c && c != 0x2a then .error .invalidCharacter else .ok (takeWhileP isKeyChar s)
  | [] => .error .invalidCharacter

/-- The digit loop of `parseNumber` (`:368-387`). -/
def numberLoop : Bytes → Bytes → Bool → Except DecodeError (Bytes × Bool × Bytes)
  | [], acc, dec => .ok (acc, dec, [])
  | c :: rest, acc, dec =>
    if isDigit c then
      if (acc ++ [c]).length > 15 + (if dec then 1 else 0) then .error .valueTooLong
      else numberLoop rest (acc ++ [c]) dec
    else if !dec && c == 0x2e then
      if acc.length > 12 then .error .valueTooLong
      else if (acc ++ [c]).length > 15 + 1 then .error .valueTooLong
      else numberLoop rest (acc ++ [c]) true
    else .ok (acc, dec, c :: rest)

/-- `parseNumber` (`:356-423`). -/
def parseNumber (s : Bytes) : Res BareItem :=
  let sign : Int := if s.head? == some 0x2d then -1 else 1
  let s := if s.head? == some 0x2d then s.tail else s
  match s with
  | [] => .error .invalidCharacter
  | c :: _ =>
    if !isDigit c then .error .invalidCharacter
    else
      match numberLoop s [] false with
      | .error e => .error e
      | .ok (num, dec, rest) =>
        if !dec then
          match parseUint64 num with
          | none => .error .valueTooLong
          | some v => .ok (.integer (sign * v), rest)
        else if num.getLast? == some 0x2e then .error .invalidCharacter
        else
          let ip := num.takeWhile (· != 0x2e)
          let fp := (num.dropWhile (· != 0x2e)).drop 1
          if fp.length > 3 then .error .valueTooLong
          else
            match parseUint64 ip, parseUint64 fp with
            | some i, some f =>
              .ok (.decimal (sign * (i * 1000 + f * 10 ^ (3 - fp.length))), rest)
            | _, _ => .error .unparseableNumericType

/-- The loop of `parseString` (`:430-454`). -/
def stringLoop : Bytes → Bytes → Res Bytes
  | [], _ => .error .unexpectedEndOfBuffer
  | c :: rest, out =>
    if c == 0x5c then
      match rest with
      | [] => .error .unexpectedEndOfBuffer
      | n :: rest' => if n != 0x22 && n != 0x5c then .error .invalidCharacter
        else stringLoop rest' (out ++ [n])
    else if c == 0x22 then .ok (out, rest)
    else if isInvalidAsciiChar c then .error .invalidCharacter
    else stringLoop rest (out ++ [c])

/-- `parseString` (`:425-455`). -/
def parseString : Bytes → Res BareItem
  | c :: rest =>
    if c != 0x22 then .error .invalidCharacter
    else
      match stringLoop rest [] with
      | .error e => .error e
      | .ok (v, r) => .ok (.string v, r)
  | [] => .error .invalidCharacter

/-- `parseToken` (`:457-470`). -/
def parseToken (s : Bytes) : Res BareItem :=
  match s with
  | c :: _ =>
    if !isAlpha c && c != 0x2a then .error .invalidCharacter
    else
      let t := takeWhileP (fun d => isTchar d || d == 0x3a || d == 0x2f) s
      .ok (.token t.1, t.2)
  | [] => .error .invalidCharacter

/-- The collection loop of `parseByteSequence` (`:477-484`). -/
def collectB64 : Bytes → Bytes → Except DecodeError (Bytes × Bytes)
  | [], acc => .ok (acc, [])
  | c :: rest, acc =>
    if c == 0x3a then .ok (acc, c :: rest)
    else if !isBase64Char c then .error .invalidCharacter
    else collectB64 rest (acc ++ [c])

/-- `parseByteSequence` (`:472-506`). -/
def parseByteSequence : Bytes → Res BareItem
  | c :: rest =>
    if c != 0x3a then .error .invalidCharacter
    else
      match collectB64 rest [] with
      | .error e => .error e
      | .ok (encoded, r) =>
        match consume 0x3a r with
        | none => .error .unexpectedEndOfBuffer
        | some r' =>
          match decodeContent encoded with
          | none => .error .undecodeableByteSequence
          | some b => .ok (.byteSeq b, r')
  | [] => .error .invalidCharacter

/-- `parseBoolean` (`:508-525`). -/
def parseBoolean : Bytes → Res BareItem
  | c :: rest =>
    if c != 0x3f then .error .invalidCharacter
    else
      match rest with
      | [] => .error .unexpectedEndOfBuffer
      | d :: r =>
        if d == 0x31 then .ok (.boolean true, r)
        else if d == 0x30 then .ok (.boolean false, r)
        else .error .invalidCharacter
  | [] => .error .invalidCharacter

/-- `parseDate` (`:527-544`). -/
def parseDate : Bytes → Res BareItem
  | c :: rest =>
    if c != 0x40 then .error .invalidCharacter
    else
      match parseNumber rest with
      | .error e => .error e
      | .ok (.integer v, r) => .ok (.date v, r)
      | .ok (_, _) => .error .invalidCharacter
  | [] => .error .invalidCharacter

/-- The loop of `parseDisplayString` (`:551-578`). -/
def displayLoop : Bytes → Bytes → Res Bytes
  | [], _ => .error .unexpectedEndOfBuffer
  | c :: rest, out =>
    if isInvalidAsciiChar c then .error .invalidCharacter
    else if c == 0x25 then
      match rest with
      | h :: l :: rest' =>
        if !isLowerHex h || !isLowerHex l then .error .invalidCharacter
        else displayLoop rest' (out ++ [(lowerHexValue h <<< 4) ||| lowerHexValue l])
      | _ => .error .invalidCharacter
    else if c == 0x22 then
      if !isValidUtf8 out then .error .invalidUtf8 else .ok (out, rest)
    else displayLoop rest (out ++ [c])

/-- `parseDisplayString` (`:546-579`). -/
def parseDisplayString (s : Bytes) : Res BareItem :=
  match consume 0x25 s with
  | none => .error .invalidCharacter
  | some s =>
    match consume 0x22 s with
    | none => .error .invalidCharacter
    | some s =>
      match displayLoop s [] with
      | .error e => .error e
      | .ok (v, r) => .ok (.displayString v, r)

/-- `parseBareItem` (`:289-317`). -/
def parseBareItem (s : Bytes) : Res BareItem :=
  match s with
  | [] => .error .unexpectedEndOfBuffer
  | first :: _ =>
    if first == 0x2d || isDigit first then parseNumber s
    else if first == 0x22 then parseString s
    else if isAlpha first || first == 0x2a then parseToken s
    else if first == 0x3a then parseByteSequence s
    else if first == 0x3f then parseBoolean s
    else if first == 0x40 then parseDate s
    else if first == 0x25 then parseDisplayString s
    else .error .invalidCharacter

/-- `parseParameters` (`:319-341`). -/
def parametersLoop : Nat → Bytes → Params → Res Params
  | 0, _, _ => .error .unexpectedEndOfBuffer
  | n + 1, s, acc =>
    match s with
    | c :: rest =>
      if c != 0x3b then .ok (acc, s)
      else
        match parseKey (removeSP rest) with
        | .error e => .error e
        | .ok (k, r) =>
          match consume 0x3d r with
          | some r' =>
            match parseBareItem r' with
            | .error e => .error e
            | .ok (v, r'') => parametersLoop n r'' (setKey acc k v)
          | none => parametersLoop n r (setKey acc k (.boolean true))
    | [] => .ok (acc, [])

/-- `parseParameters`. -/
def parseParameters (s : Bytes) : Res Params := parametersLoop (s.length + 1) s []

/-- `parseItem` (`:281-287`). -/
def parseItem (s : Bytes) : Res Item :=
  match parseBareItem s with
  | .error e => .error e
  | .ok (b, r) =>
    match parseParameters r with
    | .error e => .error e
    | .ok (p, r') => .ok (⟨b, p⟩, r')

/-- The loop of `parseInnerList` (`:260-278`). -/
def innerListLoop : Nat → Bytes → List Item → Res Member
  | 0, _, _ => .error .unexpectedEndOfBuffer
  | n + 1, s, acc =>
    if s.isEmpty then .error .unexpectedEndOfBuffer
    else
      match consume 0x29 (removeSP s) with
      | some r =>
        match parseParameters r with
        | .error e => .error e
        | .ok (p, r') => .ok (.inner acc p, r')
      | none =>
        match parseItem (removeSP s) with
        | .error e => .error e
        | .ok (it, r) =>
          match r with
          | c :: _ => if c != 0x20 && c != 0x29 then .error .invalidCharacter
            else innerListLoop n r (acc ++ [it])
          | [] => .error .invalidCharacter

/-- `parseInnerList` (`:254-279`). -/
def parseInnerList (s : Bytes) : Res Member :=
  match consume 0x28 s with
  | none => .error .invalidCharacter
  | some r => innerListLoop (r.length + 1) r []

/-- `parseItemOrInnerList` (`:233-252`). -/
def parseItemOrInnerList (s : Bytes) : Res Member :=
  if s.head? == some 0x28 then parseInnerList s
  else
    match parseItem s with
    | .error e => .error e
    | .ok (i, r) => .ok (.item i, r)

/-- The loop of `decodeList` (`:162-181`). -/
def listLoop : Nat → Bytes → SFList → Res SFList
  | 0, _, _ => .error .unexpectedEndOfBuffer
  | n + 1, s, acc =>
    match s with
    | [] => .ok (acc, [])
    | _ :: _ =>
      match parseItemOrInnerList s with
      | .error e => .error e
      | .ok (m, r) =>
        match removeOWS r with
        | [] => .ok (acc ++ [m], [])
        | c :: r' =>
          if c != 0x2c then .error .invalidCharacter
          else if (removeOWS r').isEmpty then .error .unexpectedEndOfBuffer
          else listLoop n (removeOWS r') (acc ++ [m])

/-- `decodeDictionary` lines 200-214: the member after a key. -/
def dictMember (r : Bytes) : Res Member :=
  match consume 0x3d r with
  | some r' => parseItemOrInnerList r'
  | none =>
    match parseParameters r with
    | .error e => .error e
    | .ok (p, r') => .ok (.item ⟨.boolean true, p⟩, r')

/-- The loop of `decodeDictionary` (`:193-228`). -/
def dictLoop : Nat → Bytes → Dict → Res Dict
  | 0, _, _ => .error .unexpectedEndOfBuffer
  | n + 1, s, acc =>
    match s with
    | [] => .ok (acc, [])
    | _ :: _ =>
      match parseKey s with
      | .error e => .error e
      | .ok (k, r) =>
        match dictMember r with
        | .error e => .error e
        | .ok (m, r) =>
          match removeOWS r with
          | [] => .ok (setKey acc k m, [])
          | c :: r' =>
            if c != 0x2c then .error .invalidCharacter
            else if (removeOWS r').isEmpty then .error .unexpectedEndOfBuffer
            else dictLoop n (removeOWS r') (setKey acc k m)

/-- `decodeList` (`:155-184`). -/
def decodeList (s : Bytes) : Except DecodeError SFList :=
  if !isAsciiInput s then .error .invalidCharacter
  else
    match listLoop ((removeSP s).length + 1) (removeSP s) [] with
    | .error e => .error e
    | .ok (l, _) => .ok l

/-- `decodeDictionary` (`:186-231`). -/
def decodeDictionary (s : Bytes) : Except DecodeError Dict :=
  if !isAsciiInput s then .error .invalidCharacter
  else
    match dictLoop ((removeSP s).length + 1) (removeSP s) [] with
    | .error e => .error e
    | .ok (d, _) => .ok d

/-- `decodeItem` (`:142-153`) with `finishTopLevel` (`:581-584`). -/
def decodeItem (s : Bytes) : Except DecodeError Item :=
  if !isAsciiInput s then .error .invalidCharacter
  else
    match parseItem (removeSP s) with
    | .error e => .error e
    | .ok (i, r) => if (removeSP r).isEmpty then .ok i else .error .invalidCharacter

end StructuredFields.Proxygen.Rfc9651
