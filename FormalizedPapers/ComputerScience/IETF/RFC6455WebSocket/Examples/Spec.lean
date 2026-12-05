/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6455WebSocket.FrameLaws
import FormalizedPapers.ComputerScience.IETF.RFC6455WebSocket.Message
import FormalizedPapers.ComputerScience.IETF.RFC6455WebSocket.Handshake

/-!
# Specification examples (RFC 6455 §1.3, §4.2.2, §5.2-§5.7; RFC 3629; FIPS 180-4)
-/

set_option autoImplicit false

namespace Rfc6455.Examples

open Rfc6455 Rfc6455.Frame

/-! ## §5.7 examples -/

-- A single-frame unmasked text message "Hello".
example : encode true opText none [0x48, 0x65, 0x6c, 0x6c, 0x6f] =
    [0x81, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f] := by decide
example : receive .client [0x81, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f] =
    .frame ⟨true, 0, 1, false, 5, 5, []⟩ [0x48, 0x65, 0x6c, 0x6c, 0x6f] 7 := by decide
-- A single-frame masked text message "Hello".
example : encode true opText (some [0x37, 0xfa, 0x21, 0x3d]) [0x48, 0x65, 0x6c, 0x6c, 0x6f] =
    [0x81, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58] := by decide
example : receive .server [0x81, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58] =
    .frame ⟨true, 0, 1, true, 5, 5, [0x37, 0xfa, 0x21, 0x3d]⟩ [0x48, 0x65, 0x6c, 0x6c, 0x6f] 11 := by
  decide
-- A fragmented unmasked text message: "Hel" then "lo".
example : receive .client [0x01, 0x03, 0x48, 0x65, 0x6c] =
    .frame ⟨false, 0, 1, false, 3, 3, []⟩ [0x48, 0x65, 0x6c] 5 := by decide
example : receive .client [0x80, 0x02, 0x6c, 0x6f] =
    .frame ⟨true, 0, 0, false, 2, 2, []⟩ [0x6c, 0x6f] 4 := by decide
example : Message.events [⟨false, opText, [0x48, 0x65, 0x6c]⟩, ⟨true, opContinuation, [0x6c, 0x6f]⟩] =
    [.message opText [0x48, 0x65, 0x6c, 0x6c, 0x6f]] := by decide
-- Unmasked ping and masked pong carrying "Hello".
example : encode true opPing none [0x48, 0x65, 0x6c, 0x6c, 0x6f] =
    [0x89, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f] := by decide
example : encode true opPong (some [0x37, 0xfa, 0x21, 0x3d]) [0x48, 0x65, 0x6c, 0x6c, 0x6f] =
    [0x8a, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58] := by decide
-- 256 bytes binary in a single unmasked frame: 0x82 0x7E 0x0100.
example : (encode true opBinary none (List.replicate 256 0)).take 4 = [0x82, 0x7E, 0x01, 0x00] := by
  decide +kernel
-- 64KiB binary in a single unmasked frame: 0x82 0x7F 0x0000000000010000.
example : encodeLen false 65536 = [0x7F, 0, 0, 0, 0, 0, 1, 0, 0] := by decide

/-! ## §5.2, §5.5 boundaries -/

example : encodeLen false 125 = [125] := by decide
example : encodeLen false 126 = [126, 0, 126] := by decide
example : encodeLen false 65535 = [126, 0xFF, 0xFF] := by decide
-- A 64-bit length with the most significant bit set is not well-formed.
example : receiveAny [0x82, 0x7F, 0x80, 0, 0, 0, 0, 0, 0, 0] = .fail := by decide
-- Non-minimal lengths fail.
example : receiveAny [0x82, 0x7E, 0x00, 0x05] = .fail := by decide
example : receiveAny [0x82, 0x7F, 0, 0, 0, 0, 0, 0, 0xFF, 0xFF] = .fail := by decide
-- RSV bits, reserved opcodes, long or fragmented control frames fail.
example : receiveAny [0xC1, 0x00] = .fail := by decide
example : receiveAny [0x83, 0x00] = .fail := by decide
example : receiveAny [0x8B, 0x00] = .fail := by decide
example : receiveAny [0x09, 0x00] = .fail := by decide
example : receiveAny [0x89, 0x7E, 0x00, 0x7E] = .fail := by decide
example : receiveAny [0x89, 0x7D] = .needMore := by decide
-- Masking direction (§5.1).
example : receive .server [0x81, 0x00] = .fail := by decide
example : receive .client [0x81, 0x80, 1, 2, 3, 4] = .fail := by decide

/-! ## §5.4 fragmentation -/

-- A control frame between fragments is delivered and the message completes.
example : Message.events [⟨false, opText, [0x61]⟩, ⟨true, opPing, []⟩,
    ⟨true, opContinuation, [0x62]⟩] = [.control opPing [], .message opText [0x61, 0x62]] := by decide
-- A continuation with no open message fails; so does a new data frame inside a message.
example : Message.events [⟨true, opContinuation, [0x61]⟩] = [.fail] := by decide
example : Message.events [⟨false, opText, [0x61]⟩, ⟨true, opBinary, [0x62]⟩] = [.fail] := by decide
-- §8.1: a text message that is not UTF-8 fails the connection; a binary one is delivered.
example : Message.events [⟨true, opText, [0xC0, 0x80]⟩] = [.fail] := by decide
example : Message.events [⟨true, opBinary, [0xC0, 0x80]⟩] = [.message opBinary [0xC0, 0x80]] := by
  decide

/-! ## RFC 3629 UTF-8 -/

example : Message.utf8Valid [0x48, 0x69] = true := by decide
example : Message.utf8Valid [0xC3, 0xA9] = true := by decide
example : Message.utf8Valid [0xE2, 0x82, 0xAC] = true := by decide
example : Message.utf8Valid [0xF0, 0x9F, 0x98, 0x80] = true := by decide
example : Message.utf8Valid [0xC0, 0x80] = false := by decide
example : Message.utf8Valid [0xED, 0xA0, 0x80] = false := by decide
example : Message.utf8Valid [0xF4, 0x90, 0x80, 0x80] = false := by decide
example : Message.utf8Valid [0xFF] = false := by decide
example : Message.utf8Valid [0xE2, 0x82] = false := by decide
-- The lower bounds after E0 and F0 (overlong forms) and the upper bound after F4.
example : Message.utf8Valid [0xE0, 0xA0, 0x80] = true := by decide
example : Message.utf8Valid [0xE0, 0x80, 0x80] = false := by decide
example : Message.utf8Valid [0xF0, 0x90, 0x80, 0x80] = true := by decide
example : Message.utf8Valid [0xF0, 0x80, 0x80, 0x80] = false := by decide
example : Message.utf8Valid [0xF4, 0x8F, 0xBF, 0xBF] = true := by decide
-- §5.5.2, §5.5.3: the pong for a ping carries the same application data.
example : Message.pongFor [1, 2, 3] = ⟨true, opPong, [1, 2, 3]⟩ := by decide

/-! ## Laws on examples -/

example : maskBytes [1, 2, 3, 4] (maskBytes [1, 2, 3, 4] [5, 6, 7, 8, 9]) = [5, 6, 7, 8, 9] :=
  maskBytes_maskBytes _ _

/-! ## Handshake keys (§1.3, §4.1, §4.2.1, §4.2.2) and SHA-1 -/

open Handshake in
-- §1.3: the key `dGhlIHNhbXBsZSBub25jZQ==` gets `s3pPLMBiTxaQ9kYGzzhZRbK+xOo=`.
example : accept (ascii "dGhlIHNhbXBsZSBub25jZQ==".toList) =
    ascii "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=".toList := by decide +kernel
open Handshake in
-- §1.3: surrounding whitespace in the key header value is removed before hashing.
example : accept (ascii " dGhlIHNhbXBsZSBub25jZQ==\t".toList) =
    ascii "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=".toList := by decide +kernel
open Handshake in
example : keyValid (ascii "dGhlIHNhbXBsZSBub25jZQ==".toList) = true ∧
    keyValid (ascii " dGhlIHNhbXBsZSBub25jZQ== ".toList) = true ∧
    keyValid [] = false ∧
    keyValid (ascii "dGhlIHNhbXBsZQ==".toList) = false ∧
    keyValid (ascii "AQIDBAUGBwgJCgsMDQ4PEC==".toList) = false ∧
    keyValid (ascii "AQIDBAUGBwgJCgsMDQ4PEA==".toList) = true := by decide +kernel
open Handshake in
-- §4.1 item 4: surrounding whitespace is ignored; any other difference is not.
example : clientAccepts (ascii "dGhlIHNhbXBsZSBub25jZQ==".toList)
      (ascii " s3pPLMBiTxaQ9kYGzzhZRbK+xOo= ".toList) = true ∧
    clientAccepts (ascii "dGhlIHNhbXBsZSBub25jZQ==".toList)
      (ascii "s3pPLMBiTxaQ9kYGzzhZRbK+xOp=".toList) = false := by decide +kernel
-- FIPS 180-4 / RFC 3174 test vector "abc".
example : Sha1.sha1 (Handshake.ascii "abc".toList) =
    [0xa9, 0x99, 0x3e, 0x36, 0x47, 0x06, 0x81, 0x6a, 0xba, 0x3e, 0x25, 0x71, 0x78, 0x50, 0xc2,
      0x6c, 0x9c, 0xd0, 0xd8, 0x9d] := by decide +kernel

end Rfc6455.Examples
