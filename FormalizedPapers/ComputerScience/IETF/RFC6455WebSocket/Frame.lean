/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint
import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Bytes

/-!
# RFC 6455 §5.2, §5.3 and §5.5: base framing, masking and control frames

An executable reading of the frame layer, written from the RFC text without reference to any
implementation. Octets are `UInt8`; every header field is read with `Nat` arithmetic on
`UInt8.toNat`.

* `parseHeader` is the §5.2 wire syntax: FIN, RSV1-3, opcode, MASK, the 7-bit payload length,
  the 16-bit or 64-bit extended length (network byte order), and the masking key. It accepts
  every syntactically complete header, well-formed or not.
* `Header.wellFormed` collects the §5.2 and §5.5 requirements on a frame, and `maskRule` the
  §5.1 direction rule. `receive` is the receiver's decision on a buffer: wait for more octets,
  fail the connection, or deliver one frame with its unmasked payload.
* `encode` is the sender's frame: the minimal length encoding (§5.2 "the minimal number of
  bytes MUST be used to encode the length") and masking (§5.3).
-/

set_option autoImplicit false

namespace Rfc6455.Frame

/-! ## §5.2 opcodes and §5.5 control frames -/

/-- §5.2 `%x0` continuation frame. -/
def opContinuation : Nat := 0x0
/-- §5.2 `%x1` text frame. -/
def opText : Nat := 0x1
/-- §5.2 `%x2` binary frame. -/
def opBinary : Nat := 0x2
/-- §5.2 `%x8` connection close. -/
def opClose : Nat := 0x8
/-- §5.2 `%x9` ping. -/
def opPing : Nat := 0x9
/-- §5.2 `%xA` pong. -/
def opPong : Nat := 0xA

/-- §5.2: `%x3-7` and `%xB-F` are reserved. "If an unknown opcode is received, the receiving
endpoint MUST _Fail the WebSocket Connection_." -/
def knownOpcode (op : Nat) : Bool :=
  decide (op = 0) || decide (op = 1) || decide (op = 2) || decide (op = 8) || decide (op = 9) ||
    decide (op = 10)

/-- §5.5: "Control frames are identified by opcodes where the most significant bit of the
opcode is 1." -/
def isControl (op : Nat) : Bool := decide (8 ≤ op)

/-! ## Network byte order (§5.2 "Multibyte length quantities are expressed in network byte
order") -/

/-! ## §5.3 masking -/

/-- §5.3: "Octet i of the transformed data is the XOR of octet i of the original data with
octet at index i modulo 4 of the masking key", starting from index `j`. -/
def maskFrom (key : List UInt8) : Nat → List UInt8 → List UInt8
  | _, [] => []
  | j, b :: bs => (b ^^^ key.getD (j % 4) 0) :: maskFrom key (j + 1) bs

/-- §5.3: masking and unmasking are the same transformation. -/
def maskBytes (key : List UInt8) (payload : List UInt8) : List UInt8 := maskFrom key 0 payload

/-! ## §5.2 header syntax -/

/-- A syntactically complete §5.2 header. `rsv` is RSV1-RSV3 read as a 3-bit number, `lenCode`
the 7-bit "Payload len" field, `length` the payload length the header denotes, and `key` the
masking key (empty when MASK is 0). -/
structure Header where
  /-- FIN: the final fragment of a message. -/
  fin : Bool
  /-- RSV1-RSV3 as a 3-bit number. -/
  rsv : Nat
  /-- The 4-bit opcode. -/
  opcode : Nat
  /-- MASK: the payload is masked. -/
  masked : Bool
  /-- The 7-bit "Payload len" field. -/
  lenCode : Nat
  /-- The payload length the header denotes. -/
  length : Nat
  /-- The masking key, empty when MASK is 0. -/
  key : List UInt8
  deriving DecidableEq, Repr

/-- Octets of extended payload length that follow the 7-bit field. -/
def extLen (lenCode : Nat) : Nat := if lenCode = 126 then 2 else if lenCode = 127 then 8 else 0

/-- Octets of masking key that follow the length. -/
def keyLen (masked : Bool) : Nat := if masked then 4 else 0

/-- Header size in octets. -/
def Header.size (h : Header) : Nat := 2 + extLen h.lenCode + keyLen h.masked

/-- §5.2 header syntax. `none` means the octets end inside the header. -/
def parseHeader : List UInt8 → Option (Header × List UInt8)
  | b0 :: b1 :: rest =>
    let lenCode := b1.toNat % 128
    let masked := decide (b1.toNat / 128 = 1)
    let e := extLen lenCode
    let m := keyLen masked
    if rest.length < e + m then none
    else
      let length := if e = 0 then lenCode else Stun.be (rest.take e)
      some (⟨decide (b0.toNat / 128 = 1), b0.toNat / 16 % 8, b0.toNat % 16, masked, lenCode,
        length, (rest.drop e).take m⟩, rest.drop (e + m))
  | _ => none

/-- §5.2: the length uses the minimal encoding: the 16-bit form only for 126-65535 and the
64-bit form only for 65536 and above. -/
def Header.minimalLength (h : Header) : Bool :=
  if h.lenCode = 126 then decide (126 ≤ h.length)
  else if h.lenCode = 127 then decide (65536 ≤ h.length)
  else true

/-- The requirements of §5.2 and §5.5 on a frame received with no extension negotiated:
RSV1-3 are 0 ("MUST be 0 unless an extension is negotiated"), the opcode is known, the length
is minimally encoded and its 64-bit form has the most significant bit 0, and a control frame
has FIN set and at most 125 octets of payload ("All control frames MUST have a payload length
of 125 bytes or less and MUST NOT be fragmented"). -/
def Header.wellFormed (h : Header) : Bool :=
  decide (h.rsv = 0) && knownOpcode h.opcode && h.minimalLength && decide (h.length < 2 ^ 63) &&
    (!isControl h.opcode || (h.fin && decide (h.length ≤ 125)))

/-- The receiving endpoint. -/
inductive Endpoint where
  | client
  | server
  deriving DecidableEq, Repr

/-- §5.1: "The server MUST close the connection upon receiving a frame that is not masked",
and "A client MUST close a connection if it detects a masked frame." -/
def maskRule : Endpoint → Header → Bool
  | .server, h => h.masked
  | .client, h => !h.masked

/-- The unmasked application data of a payload. -/
def unmask (h : Header) (payload : List UInt8) : List UInt8 :=
  if h.masked then maskBytes h.key payload else payload

/-- A receiver's decision on the octets at the front of its buffer. -/
inductive Outcome where
  /-- The buffer ends inside the frame. -/
  | needMore
  /-- _Fail the WebSocket Connection_ (§7.1.7). -/
  | fail
  /-- One frame: its header, its unmasked payload, and the octets it occupies. -/
  | frame (h : Header) (payload : List UInt8) (consumed : Nat)
  deriving DecidableEq, Repr

/-- Receive one frame, failing on a complete header that `ok` rejects. -/
def receiveWith (ok : Header → Bool) (bs : List UInt8) : Outcome :=
  match parseHeader bs with
  | none => .needMore
  | some (h, rest) =>
    if !ok h then .fail
    else if rest.length < h.length then .needMore
    else .frame h (unmask h (rest.take h.length)) (h.size + h.length)

/-- The role-independent frame rules (§5.2, §5.5), for a codec that serves both directions. -/
def receiveAny (bs : List UInt8) : Outcome := receiveWith Header.wellFormed bs

/-- The full receiver rules for `e`, adding the §5.1 masking direction. -/
def receive (e : Endpoint) (bs : List UInt8) : Outcome :=
  receiveWith (fun h => h.wellFormed && maskRule e h) bs

/-! ## Encoding -/

/-- §5.2 payload length encoding, with the MASK bit: the width is chosen by the length (one
octet up to 125, two up to 65535, eight above). The eight-octet form carries the length
modulo 2^64, so the wire encoding is the minimal one only for lengths below 2^64. -/
def encodeLen (masked : Bool) (n : Nat) : List UInt8 :=
  let m := if masked then 128 else 0
  if n ≤ 125 then [(m + n).toUInt8]
  else if n ≤ 65535 then (m + 126).toUInt8 :: Quic.Spec.bigEndian 2 n
  else (m + 127).toUInt8 :: Quic.Spec.bigEndian 8 n

/-- The 7-bit length field `encodeLen` writes. -/
def lenCodeOf (n : Nat) : Nat := if n ≤ 125 then n else if n ≤ 65535 then 126 else 127

/-- The masking key, when present, followed by the payload masked with it (§5.3). -/
def keyAndBody (key : Option (List UInt8)) (payload : List UInt8) : List UInt8 :=
  match key with
  | some k => k ++ maskBytes k payload
  | none => payload

/-- A frame with RSV1-3 clear (§5.2), for opcodes below 16: a larger opcode sets an RSV bit. -/
def encode (fin : Bool) (opcode : Nat) (key : Option (List UInt8)) (payload : List UInt8) :
    List UInt8 :=
  ((if fin then 128 else 0) + opcode).toUInt8 ::
    (encodeLen key.isSome payload.length ++ keyAndBody key payload)

/-- The header `encode` writes. -/
def encodedHeader (fin : Bool) (opcode : Nat) (key : Option (List UInt8)) (n : Nat) : Header :=
  ⟨fin, 0, opcode, key.isSome, lenCodeOf n, n, key.getD []⟩

end Rfc6455.Frame
