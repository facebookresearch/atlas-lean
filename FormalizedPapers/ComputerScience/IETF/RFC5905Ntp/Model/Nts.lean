/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `ntp/protocol/nts/authenticator.go`, `ntp/protocol/nts/aead.go`, `ntp/ntske/keystore.go` and `ntp/responder/server/nts.go` from meta/time (https://github.com/meta/time), commit `d92aa261e0560976eb0452011c710e35799c91d4`, distributed under the Apache License, Version 2.0 by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.Packet
import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Spec.Nts

/-!
# Model: facebook/time NTS request path

`ntp/protocol/nts/authenticator.go` (authenticator body), the nonce checks of
`ntp/protocol/nts/aead.go`, the cookie framing of `ntp/ntske/keystore.go`, and
`processNTSRequest` in `ntp/responder/server/nts.go`, at the revision named in the credit block above. Cryptography is abstract: the keystore's cookie opening and the AEAD's open and
seal are parameters, so a theorem holds for every keystore and cipher.
-/

namespace Ntp.Go

open Ntp.Spec (ExtField)

/-- `padTo4(n) = (n + 3) &^ 3`. -/
def padTo4 (n : Nat) : Nat := (n + 3) - ((n + 3) &&& 3)

/-- `authenticatorHeaderLen`. -/
def authenticatorHeaderLen : Nat := 4

/-- Errors of the authenticator path. -/
inductive AuthError
  | truncated
  | malformed
  | verify
  | tooLong
  deriving DecidableEq, Repr

/-- `ParseAuthenticatorBody`: nonce and ciphertext; trailing octets are accepted as
Additional Padding without a length check. -/
def parseAuthenticatorBody (body : List UInt8) : Except AuthError (List UInt8 × List UInt8) :=
  if body.length < authenticatorHeaderLen then .error .truncated
  else
    let nonceLen := beNat (body.take 2)
    let cipherLen := beNat ((body.drop 2).take 2)
    let required := authenticatorHeaderLen + padTo4 nonceLen + padTo4 cipherLen
    if body.length < required then .error .truncated
    else .ok ((body.drop authenticatorHeaderLen).take nonceLen,
      (body.drop (authenticatorHeaderLen + padTo4 nonceLen)).take cipherLen)

/-- `MarshalAuthenticatorBody`. -/
def marshalAuthenticatorBody (nonce ct : List UInt8) : Except AuthError (List UInt8) :=
  if 0xFFFF < nonce.length then .error .tooLong
  else if 0xFFFF < ct.length then .error .tooLong
  else .ok (beBytes 2 nonce.length ++ beBytes 2 ct.length ++ nonce ++
    zeros (padTo4 nonce.length - nonce.length) ++ ct ++ zeros (padTo4 ct.length - ct.length))

/-- The nonce checks of `Open` in `aead.go`: AES-128-GCM-SIV (30) needs exactly 12 octets,
AES-SIV-CMAC (15, 17) at least one (RFC 5297 N_MIN). No other check reads the nonce. Go's
`NewAEAD` accepts only 15, 17 and 30, so no other id reaches these checks; for other ids
the value is a placeholder. -/
def nonceSizeOK (aead : Nat) (nonce : List UInt8) : Bool :=
  if aead = 30 then nonce.length == 12 else decide (1 ≤ nonce.length)

/-- `keyLenToAEADID` (keystore.go): the session AEAD a cookie length implies. -/
def keyLenToAEADID : Nat → Option Nat
  | 16 => some 30
  | 32 => some 15
  | 64 => some 17
  | _ => none

/-- `aeadIDToKeyLen`. -/
def aeadIDToKeyLen : Nat → Option Nat
  | 30 => some 16
  | 15 => some 32
  | 17 => some 64
  | _ => none

/-- `cookieOverhead`: key ID (4), nonce (16), SIV tag (16). -/
def cookieOverhead : Nat := 4 + 16 + 16

/-- `ParseCookie`'s framing: the AEAD a cookie of this length carries. -/
def cookieAEAD (len : Nat) : Option Nat :=
  if len < cookieOverhead then none
  else if len - cookieOverhead = 0 ∨ (len - cookieOverhead) % 2 ≠ 0 then none
  else keyLenToAEADID ((len - cookieOverhead) / 2)

/-- The cryptographic operations the request path calls, left abstract. `openCookie` is
`Keystore.OpenCookie` (session AEAD and keys), `sealCookie` is `SealCookie`, `aeadOpen`
and `aeadSeal` are the negotiated AEAD's `Open` (after the nonce check) and `Seal`. -/
structure Crypto where
  /-- Open a cookie: the AEAD id and the two session keys, or `none`. -/
  openCookie : List UInt8 → Option (Nat × List UInt8 × List UInt8)
  /-- Seal a fresh cookie for an AEAD id and two keys. -/
  sealCookie : Nat → List UInt8 → List UInt8 → List UInt8
  /-- The negotiated AEAD's `Open`: id, key, then Go's `AEAD.Open(ad, nonce, ciphertext)` arguments
  in its order (associated data, nonce, ciphertext; protocol/nts/aead.go:42). -/
  aeadOpen : Nat → List UInt8 → List UInt8 → List UInt8 → List UInt8 → Option (List UInt8)
  /-- The negotiated AEAD's `Seal`: the nonce and the ciphertext. -/
  aeadSeal : Nat → List UInt8 → List UInt8 → List UInt8 → List UInt8 × List UInt8

/-- Failure classes of `processNTSRequest`. -/
inductive NtsError
  | noExtensionFields
  | extensionOrder
  | missingUniqueID
  | shortUniqueID
  | missingCookie
  | missingAuth
  | cookieOpen
  | authVerify (e : AuthError)
  | other
  deriving DecidableEq, Repr

/-- The scan's local variables. -/
structure ScanState where
  /-- The Unique Identifier body seen so far. -/
  uid : List UInt8
  /-- The cookie body seen so far. -/
  cookie : List UInt8
  /-- Placeholders counted before the authenticator. -/
  placeholders : Nat
  /-- A Unique Identifier was seen. -/
  seenUID : Bool
  /-- A cookie was seen. -/
  seenCookie : Bool
  deriving DecidableEq, Repr

/-- The initial scan state. -/
def ScanState.init : ScanState := ⟨[], [], 0, false, false⟩

/-- The `for i := range efs` loop of `processNTSRequest`: it stops at the first
authenticator and returns its index. -/
def scanLoop : List ExtField → Nat → ScanState → Except NtsError (ScanState × Option Nat)
  | [], _, st => .ok (st, none)
  | ef :: rest, i, st =>
    if ef.type = uniqueIdentifier then
      if st.seenUID || st.seenCookie then .error .extensionOrder
      else if ef.body.length < 32 then .error .shortUniqueID
      else scanLoop rest (i + 1) { st with uid := ef.body, seenUID := true }
    else if ef.type = ntsCookie then
      if !st.seenUID || st.seenCookie then .error .extensionOrder
      else scanLoop rest (i + 1) { st with cookie := ef.body, seenCookie := true }
    else if ef.type = ntsCookiePlaceholder then
      if !st.seenCookie then .error .extensionOrder
      else if ef.body.length = st.cookie.length then
        scanLoop rest (i + 1) { st with placeholders := st.placeholders + 1 }
      else scanLoop rest (i + 1) st
    else if ef.type = ntsAuthenticator then
      if !st.seenCookie then .error .missingCookie
      else .ok (st, some i)
    else scanLoop rest (i + 1) st

/-- The structural checks of `processNTSRequest`, up to `OpenCookie`. -/
def scan (efs : List ExtField) : Except NtsError (ScanState × Nat) :=
  if efs.isEmpty then .error .noExtensionFields
  else
    match scanLoop efs 0 ScanState.init with
    | .error e => .error e
    | .ok (st, idx) =>
      if !st.seenUID then .error .missingUniqueID
      else if !st.seenCookie then .error .missingCookie
      else
        match idx with
        | none => .error .missingAuth
        | some i => .ok (st, i)

/-- `maxResponseCookies`. -/
def maxResponseCookies : Nat := 32

/-- `processNTSRequest`: authenticate the request, then return the response's extension
fields, the Unique Identifier echo and the sealed authenticator. -/
def processNTSRequest (c : Crypto) (req resp : Packet) : Except NtsError (List ExtField) :=
  match scan req.extensionFields with
  | .error e => .error e
  | .ok (st, idx) =>
    match c.openCookie st.cookie with
    | none => .error .cookieOpen
    | some (aead, c2s, s2c) =>
      match req.associatedData idx with
      | .error _ => .error .other
      | .ok reqAD =>
        match parseAuthenticatorBody (req.extensionFields.getD idx ⟨0, []⟩).body with
        | .error e => .error (.authVerify e)
        | .ok (nonce, ct) =>
          if !nonceSizeOK aead nonce then .error (.authVerify .malformed)
          else
            match c.aeadOpen aead c2s reqAD nonce ct with
            | none => .error (.authVerify .verify)
            | some _ =>
              let n := min (1 + st.placeholders) maxResponseCookies
              let cookieEFs := (List.replicate n ()).map fun _ =>
                (⟨ntsCookie, c.sealCookie aead c2s s2c⟩ : ExtField)
              match marshalExtensionFields cookieEFs with
              | .error _ => .error .other
              | .ok encEFs =>
                let echo : Packet := { resp with extensionFields := [⟨uniqueIdentifier, st.uid⟩] }
                match echo.associatedData 1 with
                | .error _ => .error .other
                | .ok ad =>
                  let (rnonce, rct) := c.aeadSeal aead s2c ad encEFs
                  match marshalAuthenticatorBody rnonce rct with
                  | .error _ => .error .other
                  | .ok body => .ok [⟨uniqueIdentifier, st.uid⟩, ⟨ntsAuthenticator, body⟩]

end Ntp.Go
