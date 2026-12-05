/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Base64Url

/-!
# base64url (RFC 4648 §5, as profiled by RFC 7515 §2)

The alphabet (Table 2 of RFC 4648), the unpadded encoder `B64.encode` and the strict decoder
`B64.decodeWith` are the RFC 7516 development's, which this development reuses; this module
adds that the decoder accepts only characters of the alphabet (RFC 4648 §3.3).
-/

namespace Rfc7519.Jwt.B64

open Jose Jose.B64

/-- Every accepted character is in the base64url alphabet (RFC 4648 §3.3). -/
theorem decodeWith_alphabet {canonical : Bool} {s bs : List UInt8}
    (h : decodeWith canonical s = some bs) : ∀ c ∈ s, (value c).isSome := by
  fun_induction decodeWith canonical s generalizing bs with
  | case1 c0 c1 c2 c3 rest ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v0, h0, v1, h1, v2, h2, v3, h3, tail, ht, -⟩ := h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · exact ih ht c hc
  | case2 c0 c1 c2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v0, h0, v1, h1, v2, h2, -⟩ := h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [*]
  | case3 c0 c1 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v0, h0, v1, h1, -⟩ := h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [*]
  | case4 c => simp at h
  | case5 => simp

end Rfc7519.Jwt.B64
