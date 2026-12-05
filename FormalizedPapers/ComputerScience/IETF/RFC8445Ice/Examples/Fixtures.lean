/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8445Ice.Spec.Check
import FormalizedPapers.ComputerScience.IETF.RFC8445Ice.Spec.Nomination

/-!
# Test fixtures

`toyMac` stands in for HMAC-SHA1: a 20-octet keyed digest that changes with the key and
the text, enough to tell a right key from a wrong one in the examples. The theorems hold
for every `mac`; these values only make the examples concrete.
-/

namespace IceTest

open Stun Ice

/-- A stand-in for HMAC-SHA1 (see the module docstring). -/
def toyMac (key text : Bytes) : Bytes :=
  let s := (key ++ text).foldl (fun acc b => (acc * 31 + b.toNat) % 1000000007) 7
  (List.range 20).map (fun i => UInt8.ofNat (s / (i + 1)))

/-- ASCII octets of a string. -/
def ascii (s : String) : Bytes := s.toUTF8.toList

/-- A 96-bit transaction ID. -/
def tid1 : Bytes := List.replicate 12 0x11
/-- Another 96-bit transaction ID. -/
def tid2 : Bytes := List.replicate 12 0x22

/-- Header and attributes; Length is filled in by `appendIntegrity`. -/
def mkMsg (mtype : Nat) (tid : Bytes) (as : List Attr) : Bytes :=
  encodeHeader mtype 0 tid ++ encodeAttrs as

/-- A message with MESSAGE-INTEGRITY under `key`, then FINGERPRINT. -/
def mkSigned (key : Bytes) (mtype : Nat) (tid : Bytes) (as : List Attr) : Bytes :=
  appendFingerprint (appendIntegrity toyMac key (mkMsg mtype tid as))

/-- A native agent, with the browser's credentials as the peer's. -/
def native (role : Role) : Agent :=
  ⟨ascii "nat1", ascii "nativepasswordnativepass", ascii "brw1", ascii "browserpasswordbrowserp", role, 5⟩
/-- A browser peer, with the native agent's credentials as the peer's. -/
def browser (role : Role) : Agent :=
  ⟨ascii "brw1", ascii "browserpasswordbrowserp", ascii "nat1", ascii "nativepasswordnativepass", role, 9⟩

/-- A USERNAME attribute. -/
def uname (s : String) : Attr := ⟨attrUsername, ascii s⟩
/-- A PRIORITY attribute. -/
def prio (p : Nat) : Attr := ⟨attrPriority, enc32 p⟩
/-- A USE-CANDIDATE attribute. -/
def useCand : Attr := ⟨attrUseCandidate, []⟩
/-- An ICE-CONTROLLING attribute with this tiebreaker. -/
def ctlg (t : Nat) : Attr := ⟨attrIceControlling, enc64 t⟩
/-- An ICE-CONTROLLED attribute with this tiebreaker. -/
def ctld (t : Nat) : Attr := ⟨attrIceControlled, enc64 t⟩

/-- A browser check to the native agent with the given attributes, signed with the native
agent's password (the browser's view of the peer password). -/
def browserCheck (as : List Attr) : Bytes :=
  mkSigned (ascii "nativepasswordnativepass") msgBindingRequest tid1 as

end IceTest
