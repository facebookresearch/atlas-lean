/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Spec.ExtField

/-!
# RFC 8915 §5: NTS extension fields for NTPv4

Field types (§5.3 to §5.6), the Figure 4 authenticator layout, the §5.6 Additional
Padding rule that servers MUST enforce, and the §5.7 request requirements a server can
check before cryptography. AEAD nonce limits come from RFC 5297 §6.1 to §6.3
(AES-SIV-CMAC, ids 15 to 17: "N_MAX  is unlimited.") and RFC 8452 §6 (AES-128-GCM-SIV,
id 30: "N_MIN and N_MAX are 12").
-/

namespace Ntp.Spec

/-- §5.3: the Unique Identifier field type. -/
def uniqueIdentifier : Nat := 0x0104
/-- §5.4: the NTS Cookie field type. -/
def ntsCookie : Nat := 0x0204
/-- §5.5: the NTS Cookie Placeholder field type. -/
def cookiePlaceholder : Nat := 0x0304
/-- §5.6: the NTS Authenticator and Encrypted Extension Fields field type. -/
def ntsAuthenticator : Nat := 0x0404

/-- §5.6 Figure 4 read by a receiver, lengths and positions only: Nonce Length and Ciphertext
Length exclude padding; nonce and ciphertext each end on a word boundary; anything after
is Additional Padding. §5.6 zero-pads the nonce and the ciphertext and makes the Additional
Padding zero; this reading does not check those octets (accepting nonzero ones is
divergence 8). -/
def authFields (body : List UInt8) : Option (List UInt8 × List UInt8) :=
  match body with
  | a :: b :: c :: d :: rest =>
    if pad4 (beNat [a, b]) + pad4 (beNat [c, d]) ≤ rest.length then
      some (rest.take (beNat [a, b]), (rest.drop (pad4 (beNat [a, b]))).take (beNat [c, d]))
    else none
  | _ => none

/-- RFC 8915 §5.1 AEAD id 15, AEAD_AES_SIV_CMAC_256, the one servers MUST support
(§4.1.5). -/
def aeadAesSivCmac256 : Nat := 15
/-- AEAD id 30, AEAD_AES_128_GCM_SIV. -/
def aeadAes128GcmSiv : Nat := 30

/-- RFC 5116 N_MAX, `none` for unlimited. In RFC 5297 §6, IANA "assigned three entries from
the AEAD Registry for AES-SIV-CMAC-256 (15), AES-SIV-CMAC-384 (16), and AES-SIV-CMAC-512
(17)", and §6.1, §6.2 and §6.3 each list "N_MAX  is unlimited." (§6: "there is no practical
limit to the amount of associated data or nonce material that can be passed to SIV"), so
these ids have no finite N_MAX. The GCM-SIV ids (30, 31; numbered in RFC 8452 §10) have 12:
"N_MIN and N_MAX are 12" (§6). The last case is a placeholder for every other id, not an
RFC value (another algorithm may have a finite N_MAX); no theorem uses it, so `nReq` is
§5.6's formula only for the five ids above. -/
def nMax : Nat → Option Nat
  | 15 => none
  | 16 => none
  | 17 => none
  | 30 => some 12
  | 31 => some 12
  | _ => none

/-- §5.6: "N_REQ be the lesser of 16 and N_MAX, rounded up to the nearest multiple of 4". -/
def nReq (aead : Nat) : Nat :=
  pad4 (match nMax aead with
    | some n => min 16 n
    | none => 16)

/-- §5.6's length rule, for mode 3 (client) packets: with N_LEN the padded nonce length,
the Additional Padding is at least N_REQ − N_LEN octets. "Servers MUST enforce this
requirement by discarding any packet that does not conform to it." Mode 4 packets never
need padding; the predicate is meant for requests. It counts octets only: that the padding
octets are zero, and that the body is otherwise a well-formed authenticator (`authFields`),
are separate checks. -/
def PaddingOK (aead : Nat) (body : List UInt8) : Prop :=
  match body with
  | a :: b :: c :: d :: rest =>
    pad4 (beNat [a, b]) + pad4 (beNat [c, d]) + (nReq aead - pad4 (beNat [a, b])) ≤ rest.length
  | _ => False

/-- Decidability of the predicate above, scoped to its namespace. -/
scoped instance (aead : Nat) (body : List UInt8) : Decidable (PaddingOK aead body) := by
  unfold PaddingOK; split <;> infer_instance

/-- The fields a receiver authenticates: everything before the first authenticator. -/
def authenticatedPrefix (efs : List ExtField) : List ExtField :=
  efs.takeWhile (fun e => !decide (e.type = ntsAuthenticator))

/-- Fields of type `t`. -/
def countType (t : Nat) (efs : List ExtField) : Nat :=
  (efs.filter (fun e => decide (e.type = t))).length

/-- The cleartext placeholders facebook/time's scan counts: §5.5 makes a placeholder valid
when its body is as long as the cookie's, and callers pass the authenticated cleartext
prefix (`authenticatedPrefix`). §5.7's valid placeholders also include those inside the
encrypted plaintext, which this count does not see (divergence 3). -/
def validPlaceholders (efs : List ExtField) (cookieLen : Nat) : Nat :=
  (efs.filter (fun e => decide (e.type = cookiePlaceholder ∧ e.body.length = cookieLen))).length

/-- The shape facebook/time's scan checks before cryptography, drawn from §5.7 and §5.3
(not §5.7's whole client request): an authenticator is present, and the fields before it
hold exactly one Unique Identifier of at least 32 octets and exactly one NTS Cookie. Order
is not constrained (Figure 5 shows identifier, cookie, placeholders, authenticator; whether
that order is required is ambiguous). §5.7 also says a client sends exactly one
authenticator; the server reads up to the first one and discards what follows as
unauthenticated, so this shape does not require uniqueness, and accepting a second
authenticator is divergence 8. -/
def RequestShape (efs : List ExtField) : Prop :=
  (authenticatedPrefix efs).length < efs.length ∧
  countType uniqueIdentifier (authenticatedPrefix efs) = 1 ∧
  countType ntsCookie (authenticatedPrefix efs) = 1 ∧
  ∀ e ∈ authenticatedPrefix efs, e.type = uniqueIdentifier → 32 ≤ e.body.length

/-- Decidability of the predicate above, scoped to its namespace. -/
scoped instance (efs : List ExtField) : Decidable (RequestShape efs) := by
  unfold RequestShape; infer_instance

/-- Octets an extension field with a body of `n` octets takes on the wire. -/
def efLen (n : Nat) : Nat := 4 + pad4 n

end Ntp.Spec
