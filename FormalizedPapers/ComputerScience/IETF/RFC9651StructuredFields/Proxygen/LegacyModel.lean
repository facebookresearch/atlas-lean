/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/structuredheaders/StructuredHeadersBuffer.cpp`, `proxygen/lib/http/structuredheaders/StructuredHeadersDecoder.cpp`, `proxygen/lib/http/structuredheaders/StructuredHeadersUtilities.cpp`, `proxygen/lib/http/HTTPPriorityFunctions.cpp`, `proxygen/lib/http/codec/HTTP2Framer.cpp` and `proxygen/lib/http/codec/HQFramer.cpp` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

- `folly/base64.h`, `folly/detail/base64_detail/Base64Scalar.h`, `folly/detail/base64_detail/Base64Constants.h` and `folly/Conv.h` from folly (https://github.com/meta/folly), commit `e835c86aa0b44b3082e53464c5a55c119f7eabce`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Priority
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Model
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint

/-!
# Model: Proxygen's older Structured Headers parser and its priority functions

Transcriptions of `proxygen/lib/http/structuredheaders/StructuredHeadersBuffer.cpp`,
`StructuredHeadersDecoder.cpp` (dictionary path), `StructuredHeadersUtilities.cpp`, and
`proxygen/lib/http/HTTPPriorityFunctions.cpp`, plus the two PRIORITY_UPDATE parsers that call
`httpPriorityFromString`: `http2::parseRFC9218Priority` (`codec/HTTP2Framer.cpp`) with
`HTTP2Codec::parseRFC9218Priority`, and `hq::parsePriorityUpdate` (`codec/HQFramer.cpp`).

This parser implements a pre-RFC draft (`*base64*` binary content, identifiers, no tokens,
19-digit integers, duplicate keys rejected). Abstractions:

* `folly::tryTo<int64_t>`: the signed decimal value, failing outside
  `[-2^63, 2^63-1]`. `folly::tryTo<double>`: always succeeds on the digit/dot strings the
  parser builds; a DOUBLE is kept as its text (its value never reaches a decision).
* `std::isdigit` on the `char` peeked: ASCII digit (glibc returns false for the negative values
  of octets 0x80-0xff).
* `std::unordered_map`: an association list; `find` is `lookupKey`. `decodeDictionary` writes
  into a caller-supplied map, setting keys before a later check can fail; the model returns the
  map a fresh one holds on success and only the error on failure, which is what
  `httpPriorityFromString` observes (it constructs the map and discards it on an error,
  `HTTPPriorityFunctions.cpp:55-62`).
* `folly::base64Decode` for binary content: `Rfc9651.follyB64Decode`.
-/

namespace StructuredFields.Proxygen.Legacy

open StructuredFields.Proxygen.Rfc9651 (removeOWS consume follyB64Decode takeWhileP)

/-- `StructuredHeadersConstants.h:75-83`. -/
inductive DecodeError where
  | valueTooLong
  | invalidCharacter
  | undecodeableBinaryContent
  | unexpectedEndOfBuffer
  | unparseableNumericType
  | duplicateKey
  deriving DecidableEq, Repr

/-- `StructuredHeaderItem` (tag with `std::variant<bool, int64_t, double, std::string>`). -/
inductive Item where
  | string (s : Bytes)
  | binaryContent (b : Bytes)
  | double (text : Bytes)
  | int64 (v : Int)
  | boolean (b : Bool)
  deriving DecidableEq, Repr

/-- A parsed value and the remaining input, or the `DecodeError`. -/
abbrev Res (α : Type) := Except DecodeError (α × Bytes)

/-- `kMaxValidIntegerLength`. -/
def kMaxValidIntegerLength : Nat := 19
/-- `kMaxValidFloatLength`. -/
def kMaxValidFloatLength : Nat := 16

/-- An ASCII digit. -/
def isDigitC (c : UInt8) : Bool := 0x30 ≤ c && c ≤ 0x39
/-- A lowercase ASCII letter. -/
def isLcAlpha (c : UInt8) : Bool := 0x61 ≤ c && c ≤ 0x7a
/-- `StructuredHeadersUtilities.cpp:26-29`. -/
def isValidIdentifierChar (c : UInt8) : Bool :=
  isLcAlpha c || isDigitC c || c == 0x5f || c == 0x2d || c == 0x2a || c == 0x2f
/-- `StructuredHeadersUtilities.cpp:31-33` (`isAlpha` as in `UtilInl.h`). -/
def isValidEncodedBinaryContentChar (c : UInt8) : Bool :=
  Rfc9651.isAlpha c || isDigitC c || c == 0x2b || c == 0x2f || c == 0x3d
/-- `StructuredHeadersUtilities.cpp:35-44` on a signed `char`: 0x20-0x7e. -/
def isValidStringChar (c : UInt8) : Bool := 0x20 ≤ c && c ≤ 0x7e

/-- `isValidEncodedBinaryContent` (`StructuredHeadersUtilities.cpp:69-85`). -/
def isValidEncodedBinaryContent (s : Bytes) : Bool :=
  s.length % 4 == 0 &&
    (s.foldl (fun (st : Bool × Bool) c =>
      if c == 0x3d then (st.1, true)
      else if st.2 || !isValidEncodedBinaryContentChar c then (false, st.2) else st) (true, false)).1

/-- `folly::tryTo<int64_t>` on `[-]digits`. -/
def tryToInt64 (input : Bytes) : Option Int :=
  let neg := input.head? == some 0x2d
  let ds := if neg then input.tail else input
  if ds.isEmpty then none
  else
    let v : Int := if neg then -(digitsVal ds : Int) else digitsVal ds
    if v < -(2 ^ 63) || v > 2 ^ 63 - 1 then none else some v

/-- The digit loop of `parseNumber` (`StructuredHeadersBuffer.cpp:68-89`). `input` includes the
sign; `numDigits = input.length - (positive ? 0 : 1)`. -/
def numberLoop (positive : Bool) : Bytes → Bytes → Bool → Except DecodeError (Bytes × Bool × Bytes)
  | [], input, dbl => .ok (input, dbl, [])
  | c :: rest, input, dbl =>
    let step : Option (Bytes × Bool) :=
      if isDigitC c then some (input ++ [c], dbl)
      else if !dbl && c == 0x2e then some (input ++ [c], true)
      else none
    match step with
    | none => .ok (input, dbl, c :: rest)
    | some (input', dbl') =>
      let numDigits := input'.length - (if positive then 0 else 1)
      if !dbl' && numDigits > kMaxValidIntegerLength then .error .valueTooLong
      else if dbl' && numDigits > kMaxValidFloatLength then .error .valueTooLong
      else numberLoop positive rest input' dbl'

/-- `parseNumber` (`StructuredHeadersBuffer.cpp:44-98`). -/
def parseNumber (s : Bytes) : Res Item :=
  let positive := s.head? != some 0x2d
  let input : Bytes := if positive then [] else [0x2d]
  let s := if positive then s else s.tail
  match s with
  | [] => .error .unexpectedEndOfBuffer
  | c :: _ =>
    if !isDigitC c then .error .invalidCharacter
    else
      match numberLoop positive s input false with
      | .error e => .error e
      | .ok (input, false, rest) =>
        match tryToInt64 input with
        | none => .error .unparseableNumericType
        | some v => .ok (.int64 v, rest)
      | .ok (input, true, rest) =>
        if input.getLast? == some 0x2e then .error .invalidCharacter
        else .ok (.double input, rest)

/-- `parseBoolean` (`:100-121`): the boolean must end the buffer. The source `CHECK`s the leading
`?`, which its only caller (`parseItem`) has already peeked; the model fails instead. -/
def parseBoolean : Bytes → Res Item
  | 0x3f :: rest =>
    match rest with
    | [] => .error .unexpectedEndOfBuffer
    | ch :: r =>
      if ch != 0x30 && ch != 0x31 then .error .invalidCharacter
      else if !r.isEmpty then .error .valueTooLong
      else .ok (.boolean (ch == 0x31), r)
  | _ => .error .invalidCharacter

/-- The loop of `parseBinaryContent` (`:136-160`). -/
def binaryLoop : Bytes → Bytes → Res Item
  | [], _ => .error .unexpectedEndOfBuffer
  | c :: rest, out =>
    if c == 0x2a then
      if !isValidEncodedBinaryContent out then .error .undecodeableBinaryContent
      else
        match follyB64Decode out with
        | none => .error .undecodeableBinaryContent
        | some b => .ok (.binaryContent b, rest)
    else if !isValidEncodedBinaryContentChar c then .error .invalidCharacter
    else binaryLoop rest (out ++ [c])

/-- `parseBinaryContent`: `*`, then the loop above. -/
def parseBinaryContent : Bytes → Res Item
  | c :: rest => if c != 0x2a then .error .invalidCharacter else binaryLoop rest []
  | [] => .error .unexpectedEndOfBuffer

/-- The loop of `parseString` (`:235-262`). -/
def stringLoop : Bytes → Bytes → Res Item
  | [], _ => .error .unexpectedEndOfBuffer
  | c :: rest, out =>
    if c == 0x5c then
      match rest with
      | [] => .error .unexpectedEndOfBuffer
      | n :: rest' => if n != 0x22 && n != 0x5c then .error .invalidCharacter
        else stringLoop rest' (out ++ [n])
    else if c == 0x22 then .ok (.string out, rest)
    else if !isValidStringChar c then .error .invalidCharacter
    else stringLoop rest (out ++ [c])

/-- `parseString`: a double quote, then the loop above. -/
def parseString : Bytes → Res Item
  | c :: rest => if c != 0x22 then .error .invalidCharacter else stringLoop rest []
  | [] => .error .unexpectedEndOfBuffer

/-- `parseItem` (`:23-42`): optional whitespace first, then dispatch. No tokens. -/
def parseItem (s : Bytes) : Res Item :=
  match removeOWS s with
  | [] => .error .unexpectedEndOfBuffer
  | c :: r =>
    if c == 0x22 then parseString (c :: r)
    else if c == 0x2a then parseBinaryContent (c :: r)
    else if isDigitC c || c == 0x2d then parseNumber (c :: r)
    else if c == 0x3f then parseBoolean (c :: r)
    else .error .invalidCharacter

/-- `parseIdentifier(std::string&)` (`:178-198`). -/
def parseIdentifier (s : Bytes) : Res Bytes :=
  match s with
  | [] => .error .unexpectedEndOfBuffer
  | c :: _ =>
    if !isLcAlpha c then .error .invalidCharacter else .ok (takeWhileP isValidIdentifierChar s)

/-- A parsed dictionary: its keys and items. -/
abbrev Dictionary := List (Bytes × Item)

/-- `decodeMap` with `MapType::DICTIONARY` (`StructuredHeadersDecoder.cpp:101-161`). -/
def dictLoop : Nat → Bytes → Dictionary → Except DecodeError Dictionary
  | 0, _, _ => .error .unexpectedEndOfBuffer
  | n + 1, s, acc =>
    if s.isEmpty then .error .unexpectedEndOfBuffer
    else
      match parseIdentifier (removeOWS s) with
      | .error e => .error e
      | .ok (key, r) =>
        if (lookupKey acc key).isSome then .error .duplicateKey
        else
          let item : Res Item :=
            match consume 0x3d r with
            | none => .ok (.boolean true, r)
            | some r' => parseItem r'
          match item with
          | .error e => .error e
          | .ok (v, r) =>
            let acc := acc ++ [(key, v)]
            if r.isEmpty then .ok acc
            else
              match consume 0x2c (removeOWS r) with
              | none => .error .invalidCharacter
              | some r' => dictLoop n r' acc

/-- `decodeDictionary` (`StructuredHeadersDecoder.cpp:59-61`). -/
def decodeDictionary (s : Bytes) : Except DecodeError Dictionary :=
  dictLoop ((removeOWS s).length + 1) (removeOWS s) []

/-! ## `HTTPPriorityFunctions.cpp` -/

/-- `HTTPPriority` (`HTTPMessage.h:42-66`); `urgency` is a 3-bit field. -/
structure HTTPPriority where
  /-- `urgency`. -/
  urgency : Nat
  /-- `incremental`. -/
  incremental : Bool
  /-- `orderId`. -/
  orderId : Nat
  /-- `paused`. -/
  paused : Bool
  /-- `requiredBps`. -/
  requiredBps : Nat
  deriving DecidableEq, Repr

/-- `HTTPPriority{}`: `kDefaultHttpPriorityUrgency = 3`, `kDefaultHttpPriorityIncremental =
true` ("different from the draft"), order 0, not paused, rate 0. -/
def HTTPPriority.default : HTTPPriority := ⟨3, true, 0, false, 0⟩

/-- `getWithDefault<int64_t>`: `(value, missing, malformed)`. -/
def getInt (d : Dictionary) (k : Bytes) (dflt : Int) : Int × Bool × Bool :=
  match lookupKey d k with
  | none => (dflt, true, false)
  | some (.int64 v) => (v, false, false)
  | some _ => (dflt, false, true)

/-- `getWithDefault<bool>`. -/
def getBool (d : Dictionary) (k : Bytes) (dflt : Bool) : Bool × Bool × Bool :=
  match lookupKey d k with
  | none => (dflt, true, false)
  | some (.boolean b) => (b, false, false)
  | some _ => (dflt, false, true)

/-- `httpPriorityFromString` (`HTTPPriorityFunctions.cpp:43-90`). -/
def httpPriorityFromString (s : Bytes) : Option HTTPPriority :=
  if s.isEmpty then none
  else
    match decodeDictionary s with
    | .error _ => none
    | .ok d =>
      let (u, uMissing, uBad) := getInt d [0x75] 3
      let (i, iMissing, iBad) := getBool d [0x69] false
      let (o, oMissing, oBad) := getInt d [0x6f] 0
      let (p, pMissing, pBad) := getBool d [0x70] false
      let (r, rMissing, rBad) := getInt d [0x72] 0
      let malformed := uBad || iBad || oBad || pBad || rBad
      if u > 7 || u < 0 || o < 0 || r < 0 ||
          (uMissing && iMissing && oMissing && pMissing && rMissing) || malformed then none
      else some ⟨u.toNat, i, o.toNat % 2 ^ 32, p, r.toNat⟩

/-! ## PRIORITY_UPDATE receivers -/

/-- `ErrorCode` values used here. -/
inductive H2Error where
  | protocolError
  | frameSizeError
  deriving DecidableEq, Repr

/-- The outcome of an HTTP/2 PRIORITY_UPDATE. -/
inductive H2Result where
  | connectionError (e : H2Error)
  /-- `onPriority(priStream, httpPri.value_or(HTTPPriority{}))`. -/
  | onPriority (stream : Nat) (p : HTTPPriority)
  deriving DecidableEq, Repr

/-- `http2::parseRFC9218Priority` (`HTTP2Framer.cpp:324-340`) followed by
`HTTP2Codec::parseRFC9218Priority` (`HTTP2Codec.cpp:711-723`). -/
def h2ParsePriorityUpdate (frameStream : Nat) (payload : Bytes) : H2Result :=
  if frameStream != 0 then .connectionError .protocolError
  else if payload.length ≤ 4 then .connectionError .frameSizeError
  else
    match payload with
    | b0 :: b1 :: b2 :: b3 :: value =>
      .onPriority (Spec.uint31 b0 b1 b2 b3)
        ((httpPriorityFromString value).getD HTTPPriority.default)
    | _ => .connectionError .frameSizeError

/-- `HTTP3::ErrorCode` values used here. -/
inductive H3Error where
  | idError
  | frameError
  deriving DecidableEq, Repr

/-- The outcome of an HTTP/3 PRIORITY_UPDATE. -/
inductive H3Result where
  | error (e : H3Error)
  | onPriority (id : Nat) (p : HTTPPriority)
  deriving DecidableEq, Repr

/-- `hq::parsePriorityUpdate` (`HQFramer.cpp:178-199`); `decodeQuicInteger` is the RFC 9000
varint decoder. -/
def hqParsePriorityUpdate (payload : Bytes) : H3Result :=
  match Quic.Spec.readVarint payload with
  | none => .error .idError
  | some (id, value) =>
    match httpPriorityFromString value with
    | none => .error .frameError
    | some p => .onPriority id p

end StructuredFields.Proxygen.Legacy
