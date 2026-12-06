/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint

/-!
# RFC 9000 §16: variable-length integers (reader only)

Appendix A.1 `ReadVarint` (Figure 45), the reader every frame and transport parameter
field below uses, is `Quic.Spec.readVarint` of the RFC 9000 codec development; this module
adds the one fact about it the frame proofs need beyond that development.
-/

namespace Quic.Spec

/-- The unread rest is strictly shorter than the input, so field-by-field parsing
terminates. -/
theorem readVarint_length {bytes rest : List UInt8} {value : Nat}
    (h : readVarint bytes = some (value, rest)) : rest.length < bytes.length := by
  match bytes, h with
  | v :: data, h =>
    simp only [readVarint] at h
    split at h
    · contradiction
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [List.length_drop, List.length_cons]
      omega_nc

end Quic.Spec
