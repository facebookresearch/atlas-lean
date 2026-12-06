/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Frame

/-! # Proxygen's datagram handling against RFC 9297 §2.1 and RFC 9298 §5 -/

set_option autoImplicit false

namespace ProxygenH3

private theorem dqi8' (bs : List UInt8) :
    Model.decodeQuicInteger bs 8 = (Spec.varint bs).map fun p => (UInt64.ofNat p.1, p.2) := by
  rw [decodeQuicInteger_eq]
  cases h : Spec.varint bs with
  | none => rfl
  | some p => have := varint_length h; dsimp only; rw [ite_eq_right (by omega)]; rfl

/-- Proxygen accepts exactly the HTTP/3 Datagrams RFC 9297 §2.1 accepts, with the same stream ID
and payload. **Difference D8:** it fails with HTTP_GENERAL_PROTOCOL_ERROR where §2.1 names
H3_DATAGRAM_ERROR; RFC 9114 §8.1 lets an endpoint decline the more specific code. -/
theorem h3Datagram_spec (bs : List UInt8) :
    (match Model.h3Datagram bs, Spec.h3Datagram bs with
      | .ok r, .ok s => r = s
      | .error e, .error f => e = .generalProtocolError ∧ f = .datagramError
      | _, _ => False) := by
  simp only [Model.h3Datagram, Spec.h3Datagram, dqi8']
  cases h : Spec.varint bs with
  | none => exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨q, n⟩ := p
    have hq := varint_lt h
    have hqn : (UInt64.ofNat q).toNat = q := by rw [UInt64.toNat_ofNat']; omega
    simp only [Option.map_some, hqn]
    by_cases hg : q > 2 ^ 60 - 1
    · rw [ite_eq_left hg, ite_eq_left hg]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hg, ite_eq_right hg]; simp; omega

/-- `stripContextId` returns the UDP payload exactly when RFC 9298 §5 delivers one, for payloads
of at most 65527 octets. **Source observation D9:** the helper also returns a longer Context ID 0
payload, for which §5 requires aborting the stream; aborting would be its callers' job, and they
are not modeled. -/
theorem stripContextId_spec (bs : List UInt8) :
    Model.stripContextId bs =
      match Spec.udpPayload bs with
      | .payload p => some p
      | .drop => none
      | .abort =>
        match Spec.varint bs with
        | some (_, n) => some (bs.drop n)
        | none => none := by
  simp only [Model.stripContextId, Spec.udpPayload]
  by_cases he : bs = []
  · subst he; rfl
  rw [ite_eq_right he, dqi8']
  cases h : Spec.varint bs with
  | none => rfl
  | some p =>
    obtain ⟨c, n⟩ := p
    have hc := varint_lt h
    simp only [Option.map_some]
    by_cases h0 : c = 0
    · subst h0
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      by_cases hl : (bs.drop n).length > 65527
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl]
    · have : UInt64.ofNat c ≠ 0 := by
        intro hz; apply h0; have := congrArg UInt64.toNat hz; rw [UInt64.toNat_ofNat'] at this
        simp at this; omega
      rw [ite_eq_left this, ite_eq_left h0]

/-- The UDP payload `prependContextId` frames is the one `stripContextId` returns. -/
theorem strip_prepend (p : List UInt8) : Model.stripContextId (Model.prependContextId p) = some p := by
  have hv : Spec.varint (0x00 :: p) = some (0, 1) := varint_append (bs := [0x00]) p (by decide)
  have h : Model.decodeQuicInteger (0x00 :: p) 8 = some (0, 1) := by
    rw [decodeQuicInteger_eq, hv]; rfl
  simp [Model.stripContextId, Model.prependContextId, h]

end ProxygenH3
