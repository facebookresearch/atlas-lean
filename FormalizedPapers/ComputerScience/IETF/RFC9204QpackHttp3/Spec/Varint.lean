/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint

/-!
# QUIC variable-length integers (RFC 9000 §16)

HTTP/3 frame headers (RFC 9114 §7.1), capsules (RFC 9297 §3.2), HTTP/3 Datagrams (RFC 9297
§2.1), CONNECT-UDP context identifiers (RFC 9298 §4) and Binary HTTP (RFC 9292 §3) use this
encoding. `Spec.varint` is RFC 9000 Appendix A.1 `ReadVarint` as the RFC9000QuicCodec
development defines it (`Quic.Spec.readVarint`), with the number of octets read in place of the
unread suffix; its lemmas follow from `Quic.Spec.readVarint_eq_some_iff`.
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Spec

/-- RFC 9000 §16 read by Appendix A.1 `ReadVarint` (`Quic.Spec.readVarint`): the value and the
number of octets it occupies; `none` means the octets end inside the integer. -/
def varint (bs : List UInt8) : Option (Nat × Nat) :=
  (Quic.Spec.readVarint bs).map fun r => (r.1, bs.length - r.2.length)

end Spec

/-- A complete integer is a Table 4 encoding, `2 ^ k` octets long, followed by the rest. -/
theorem varint_eq_some_iff (bs : List UInt8) (v n : Nat) :
    Spec.varint bs = some (v, n) ↔
      ∃ k rest, Quic.Spec.Fits k v ∧ n = 2 ^ k ∧ bs = Quic.Spec.encodeVarint k v ++ rest := by
  unfold Spec.varint
  constructor
  · intro h
    obtain ⟨⟨v', rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨k, hk, rfl⟩ := (Quic.Spec.readVarint_eq_some_iff _ _ _).mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨k, rest, hk, by simp [Quic.Spec.encodeVarint, Quic.Spec.length_bigEndian], rfl⟩
  · rintro ⟨k, rest, hk, rfl, rfl⟩
    rw [(Quic.Spec.readVarint_eq_some_iff _ rest v).mpr ⟨k, hk, rfl⟩]
    simp [Quic.Spec.encodeVarint, Quic.Spec.length_bigEndian]

/-- A complete integer stays complete, with the same value and length, when octets follow it. -/
theorem varint_append {bs : List UInt8} {v n : Nat} (rest : List UInt8)
    (h : Spec.varint bs = some (v, n)) : Spec.varint (bs ++ rest) = some (v, n) := by
  obtain ⟨k, r, hk, rfl, rfl⟩ := (varint_eq_some_iff _ _ _).mp h
  exact (varint_eq_some_iff _ _ _).mpr ⟨k, r ++ rest, hk, rfl, by simp⟩

/-- The length is 1, 2, 4 or 8 and fits in the octets read. -/
theorem varint_length {bs : List UInt8} {v n : Nat} (h : Spec.varint bs = some (v, n)) :
    1 ≤ n ∧ n ≤ 8 ∧ n ≤ bs.length := by
  obtain ⟨k, rest, hk, rfl, rfl⟩ := (varint_eq_some_iff _ _ _).mp h
  have hk4 : k < 4 := hk.1
  simp only [Quic.Spec.encodeVarint, List.length_append, Quic.Spec.length_bigEndian]
  refine ⟨Nat.one_le_two_pow, ?_, by omega⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

/-- A QUIC integer is below `2^62`. -/
theorem varint_lt {bs : List UInt8} {v n : Nat} (h : Spec.varint bs = some (v, n)) : v < 2 ^ 62 := by
  unfold Spec.varint at h
  obtain ⟨⟨v', rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  rw [← he.1]; exact Quic.Spec.readVarint_lt hr

/-- A strict prefix of a complete integer is incomplete. -/
theorem varint_prefix_none {bs rest : List UInt8} {v n : Nat}
    (h : Spec.varint (bs ++ rest) = some (v, n)) (hlt : bs.length < n) : Spec.varint bs = none := by
  cases h' : Spec.varint bs with
  | none => rfl
  | some p =>
    obtain ⟨v', n'⟩ := p
    rw [varint_append rest h'] at h
    cases h
    obtain ⟨-, -, hl⟩ := varint_length h'
    omega

end ProxygenH3
