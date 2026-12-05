/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# Proxygen's QUIC integer decoder

Proxygen's parsers call `quic::follyutils::decodeQuicInteger(cursor, atMost)` (mvfst
`quic/folly_utils/Utils.cpp:13-50`). Its body is that of `quic::decodeQuicInteger` (mvfst
`quic/codec/QuicInteger.cpp:31-69`) statement for statement, on a `folly::io::Cursor` instead of
a `ContiguousReadCursor`: only the logged length (`totalLength()` for `remaining()`) and the pull
after the same `canAdvance` check (`pull` for `tryPull`) differ. `Model.decodeQuicInteger` is
therefore the RFC9000QuicCodec transcription `Quic.Mvfst.decodeQuicInteger`, with the advanced
cursor dropped; IMPLEMENTATION.md records the file identity at the two mvfst pins.
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Model

/-- `quic::follyutils::decodeQuicInteger(cursor, atMost)` as `Quic.Mvfst.decodeQuicInteger`: the
value and the number of octets read. `atMost` is compared only with 0 and with the expected
length, which is at most 8 (Utils.cpp:17, :35), so it is passed clamped to 8. -/
def decodeQuicInteger (bs : List UInt8) (atMost : Nat) : Option (UInt64 × Nat) :=
  (Quic.Mvfst.decodeQuicInteger bs (UInt64.ofNat (min atMost 8))).map Prod.fst

private theorem length_pos : ∀ n : Fin 256,
    1 ≤ ((1 : UInt8) <<< ((UInt8.ofNat n.val >>> 6) &&& 0x03)).toNat := by decide +kernel

/-- A successful decode reads at least one octet. -/
theorem decodeQuicInteger_pos {bs : List UInt8} {a : Nat} {v : UInt64} {n : Nat}
    (h : decodeQuicInteger bs a = some (v, n)) : 1 ≤ n := by
  unfold decodeQuicInteger Quic.Mvfst.decodeQuicInteger at h
  obtain ⟨⟨⟨v', n'⟩, rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  split at hr
  · cases hr
  · dsimp only at hr
    split at hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at hr; omega
    · split at hr
      · cases hr
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        rw [← hr.1.2]
        have := length_pos ⟨(bs.headD 0).toNat, (bs.headD 0).toNat_lt⟩
        simpa using this

end Model

end ProxygenH3
