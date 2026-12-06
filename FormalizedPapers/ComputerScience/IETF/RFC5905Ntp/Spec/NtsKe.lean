/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Basic

/-!
# RFC 8915 §4: NTS Key Establishment records

Figure 2: a Critical Bit, a 15-bit Record Type, a 16-bit Body Length counting the body
only, and the body (unpadded). §4.1 defines types 0 to 7; §4.1.3 error codes 0 to 2.
-/

namespace Ntp.Spec

/-- An NTS-KE record. -/
structure Record where
  /-- The Critical Bit. -/
  critical : Bool
  /-- Record Type (15 bits). -/
  type : Nat
  /-- Record Body. -/
  body : List UInt8
  deriving DecidableEq, Repr

/-- Figure 2 on the wire. -/
def Record.encode (r : Record) : List UInt8 :=
  beBytes 2 ((if r.critical then 32768 else 0) + r.type) ++ beBytes 2 r.body.length ++ r.body

/-- Field widths: a 15-bit type and a 16-bit body length. -/
def Record.WellFormed (r : Record) : Prop := r.type < 32768 ∧ r.body.length < 65536

/-- A record sequence on the wire. -/
def encodeRecords (rs : List Record) : List UInt8 := (rs.map Record.encode).flatten

/-- §4.1.1 End of Message. -/
def recEndOfMessage : Nat := 0
/-- §4.1.2 NTS Next Protocol Negotiation. -/
def recNextProtocol : Nat := 1
/-- §4.1.3 Error. -/
def recError : Nat := 2
/-- §4.1.4 Warning. -/
def recWarning : Nat := 3
/-- §4.1.5 AEAD Algorithm Negotiation. -/
def recAEAD : Nat := 4
/-- §4.1.6 New Cookie for NTPv4. -/
def recNewCookie : Nat := 5
/-- §4.1.7 NTPv4 Server Negotiation. -/
def recServer : Nat := 6
/-- §4.1.8 NTPv4 Port Negotiation. -/
def recPort : Nat := 7

/-- §4.1.3 error 0: Unrecognized Critical Record. -/
def errUnrecognizedCritical : Nat := 0
/-- §4.1.3 error 1: Bad Request. -/
def errBadRequest : Nat := 1
/-- §4.1.3 error 2: Internal Server Error. -/
def errInternalServer : Nat := 2

/-- §4.1.2 and §4.1.5 bodies: a sequence of 16-bit unsigned integers. -/
def u16s : List UInt8 → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: rest => (u16s rest).map (beNat [a, b] :: ·)

/-- Records of type `t`. -/
def countRec (t : Nat) (rs : List Record) : Nat :=
  (rs.filter (fun r => decide (r.type = t))).length

/-- §5.1: the five-octet exporter context, Protocol ID 0 (NTPv4), the AEAD id, and 0x00
for C2S or 0x01 for S2C. -/
def exporterContext (aead : Nat) (s2c : Bool) : List UInt8 :=
  [0, 0, UInt8.ofNat (aead / 256), UInt8.ofNat aead, if s2c then 1 else 0]

end Ntp.Spec
