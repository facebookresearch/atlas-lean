/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6455WebSocket.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Octets

/-!
# RFC 6455 §5.4 fragmentation, §5.5 control frames between fragments, and §8.1 text

`step` is a receiver's message layer over frames that already passed `Frame.receive`. It
follows §5.4: an unfragmented message is one frame with FIN set and a non-zero opcode; a
fragmented message is a first frame with FIN clear and a non-zero opcode, then zero or more
continuation frames with FIN clear, then a continuation frame with FIN set; "Control frames
(see Section 5.5) MAY be injected in the middle of a fragmented message"; and "the fragments
of one message MUST NOT be interleaved between the fragments of another message unless an
extension has been negotiated". A continuation frame with no message open, or a new data
frame while one is open, fails the connection. A text message whose data is not UTF-8 fails
the connection (§8.1: "When an endpoint is to interpret a byte stream as UTF-8 but finds that
the byte stream is not, in fact, a valid UTF-8 stream, that endpoint MUST _Fail the WebSocket
Connection_"; §5.6). UTF-8 is the RFC 3629 §4 syntax.
-/

set_option autoImplicit false

namespace Rfc6455.Message

open Frame

/-- `UTF8-octets = *( UTF8-char )` (RFC 3629 §4): the RFC 3629 validator of the RFC 9309
development, with every ASCII octet allowed. -/
def utf8Valid (bs : List UInt8) : Bool := Robots.validUtf8With (fun _ => true) bs

/-- A frame as the message layer sees it: FIN, opcode, unmasked payload. -/
structure Rx where
  /-- FIN. -/
  fin : Bool
  /-- The opcode. -/
  opcode : Nat
  /-- The unmasked payload. -/
  payload : List UInt8
  deriving DecidableEq, Repr

/-- What the message layer delivers. -/
inductive Event where
  /-- A complete data message (text or binary) and its data. -/
  | message (opcode : Nat) (data : List UInt8)
  /-- A control frame, delivered as it arrives. -/
  | control (opcode : Nat) (payload : List UInt8)
  /-- _Fail the WebSocket Connection_. -/
  | fail
  deriving DecidableEq, Repr

/-- The opcode and data so far of a fragmented message, if one is open. -/
abbrev State := Option (Nat × List UInt8)

/-- Deliver a complete message, checking text against §8.1. -/
def complete (op : Nat) (data : List UInt8) : Event :=
  if op = opText && !utf8Valid data then .fail else .message op data

/-- §5.4: one frame. -/
def step (s : State) (f : Rx) : State × Option Event :=
  if isControl f.opcode then (s, some (.control f.opcode f.payload))
  else if f.opcode = opContinuation then
    match s with
    | none => (none, some .fail)
    | some (op, acc) =>
      if f.fin then (none, some (complete op (acc ++ f.payload)))
      else (some (op, acc ++ f.payload), none)
  else
    match s with
    | some _ => (none, some .fail)
    | none =>
      if f.fin then (none, some (complete f.opcode f.payload))
      else (some (f.opcode, f.payload), none)

/-- The events a frame sequence produces, stopping at the first failure. -/
def run : State → List Rx → List Event
  | _, [] => []
  | s, f :: fs =>
    match step s f with
    | (_, some .fail) => [.fail]
    | (s', some e) => e :: run s' fs
    | (s', none) => run s' fs

/-- §5.5.3: a Pong sent in response to a Ping "MUST have identical 'Application data'". The
content of that reply; when §5.5.2 obliges an endpoint to send it (and its exceptions and timing)
is out of scope (COVERAGE.md). -/
def pongFor (ping : List UInt8) : Rx := ⟨true, opPong, ping⟩

/-- The messages of a frame sequence, from the initial state. -/
def events (fs : List Rx) : List Event := run none fs

end Rfc6455.Message
