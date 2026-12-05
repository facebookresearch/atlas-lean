/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Spec.Base64
import FormalizedPapers.ComputerScience.IETF.RFC6455WebSocket.Sha1

/-!
# The WebSocket opening handshake keys (RFC 6455 §1.3, §4.1, §4.2.1, §4.2.2)

The server's `Sec-WebSocket-Accept` is the base64 encoding of the SHA-1 of the client's
`Sec-WebSocket-Key` (as sent without surrounding whitespace, not base64-decoded) followed by the
fixed GUID (§1.3, §4.2.2 step 5.4).
§4.2.1 item 5 requires the key to be "a base64-encoded value that, when decoded, is 16 bytes in
length", and a server receiving a handshake that fails a requirement "MUST stop processing the
client's handshake and return an HTTP response with an appropriate error code". §4.1 item 4 has
the client compare the accept value ignoring leading and trailing whitespace.

Header values are octet lists; keys, the GUID and accept values are ASCII. Base64 is the RFC 4648
§4 codec of the RFC 4648 development (`FollyCodec.Spec.Base64`, Table 1 alphabet, padded), whose
strict decoder accepts exactly the outputs of its encoder.
-/

set_option autoImplicit false

namespace Rfc6455.Handshake

open FollyCodec.Spec

/-- The octets of an ASCII character list. -/
def ascii (s : List Char) : List UInt8 := s.map (fun c => c.toNat.toUInt8)

/-- §1.3 and §4.2.2: the fixed GUID `258EAFA5-E914-47DA-95CA-C5AB0DC85B11`. -/
def guid : List UInt8 :=
  ascii ['2', '5', '8', 'E', 'A', 'F', 'A', '5', '-', 'E', '9', '1', '4', '-', '4', '7', 'D', 'A',
    '-', '9', '5', 'C', 'A', '-', 'C', '5', 'A', 'B', '0', 'D', 'C', '8', '5', 'B', '1', '1']

/-- `OWS` octets: SP and HTAB (RFC 9110 §5.6.3). -/
def isOWS (b : UInt8) : Bool := decide (b = 0x20) || decide (b = 0x09)

/-- Remove leading and trailing `OWS`. -/
def trimOWS (s : List UInt8) : List UInt8 := ((s.dropWhile isOWS).reverse.dropWhile isOWS).reverse

/-- §4.2.2 step 5.4 and §1.3: the `Sec-WebSocket-Accept` value for a key header value. §1.3
takes the value "as present in the header field ... minus any leading and trailing whitespace"
before appending the GUID. -/
def accept (key : List UInt8) : List UInt8 :=
  Base64.encode Base64.std true (Sha1.sha1 (trimOWS key ++ guid))

/-- §4.2.1 item 5: the key header value, without surrounding whitespace, is the base64 encoding
of exactly 16 octets. -/
def keyValid (key : List UInt8) : Bool :=
  match Base64.decode Base64.std true (trimOWS key) with
  | some bs => decide (bs.length = 16)
  | none => false

/-- §4.1 item 4: the client accepts the server's value iff, ignoring leading and trailing
whitespace, it equals `accept key`. -/
def clientAccepts (key value : List UInt8) : Bool := decide (trimOWS value = accept key)

/-- A key is valid exactly when, without surrounding whitespace, it is the encoding of some 16
octets: the RFC 4648 decoder accepts only canonical encodings. -/
theorem keyValid_iff (key : List UInt8) :
    keyValid key = true ↔
      ∃ n : List UInt8, n.length = 16 ∧ Base64.encode Base64.std true n = trimOWS key := by
  unfold keyValid
  constructor
  · intro h
    split at h
    · rename_i bs hbs
      exact ⟨bs, by simpa using h, Base64.encode_decode true _ _ hbs⟩
    · simp at h
  · rintro ⟨n, hn, he⟩
    rw [← he, Base64.decode_encode Base64.std_valid true]
    simp [hn]

end Rfc6455.Handshake
