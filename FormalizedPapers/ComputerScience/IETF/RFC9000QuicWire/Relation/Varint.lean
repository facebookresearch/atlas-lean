/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Varint

/-!
# mvfst `decodeQuicInteger` computes RFC 9000 Appendix A.1 `ReadVarint`

Every frame and transport parameter proof rewrites the model's integer reads with
`decodeQuicInteger_eq_readVarint`, which the RFC 9000 codec development proves for the same
mvfst function; this module adds the consequences the frame proofs use.
-/

namespace Quic.Relation

open Quic.Mvfst Quic.Spec

/-- A value `readVarint` returns is below 2^62, so the `uint64_t` holding it converts back
to the same natural number. -/
theorem toNat_ofNat_of_readVarint {c r : List UInt8} {v : Nat}
    (h : readVarint c = some (v, r)) : (UInt64.ofNat v).toNat = v := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_trans (readVarint_lt h) (by decide))

/-- Integer reads return values below 2^62, so `toNat` of the `uint64_t` is the value. -/
theorem decodeQuicInteger_toNat {cursor rest : List UInt8} {v : UInt64} {n : Nat}
    (h : decodeQuicInteger cursor = some ((v, n), rest)) :
    ∃ value, readVarint cursor = some (value, rest) ∧ v.toNat = value ∧ value < 2 ^ 62 ∧
      n = cursor.length - rest.length := by
  rw [decodeQuicInteger_eq_readVarint] at h
  cases hr : readVarint cursor with
  | none => rw [hr] at h; contradiction
  | some r =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨r.1, rfl, toNat_ofNat_of_readVarint hr, readVarint_lt hr, rfl⟩

end Quic.Relation
