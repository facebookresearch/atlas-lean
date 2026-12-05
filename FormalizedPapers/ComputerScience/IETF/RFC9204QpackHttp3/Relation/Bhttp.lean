/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Bhttp
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Varint

/-! # Proxygen's Binary HTTP framing indicator against RFC 9292 §3.3 -/

set_option autoImplicit false

namespace ProxygenH3

/-- Proxygen reads the framing indicator as §3.3 does, for every encoding of every value. -/
theorem framing_eq (bs : List UInt8) : Model.framing bs = Spec.framing bs := by
  simp only [Model.framing, Spec.framing]
  rw [decodeQuicInteger_eq]
  cases h : Spec.varint bs with
  | none => rfl
  | some p =>
    obtain ⟨v, n⟩ := p
    have hl := varint_length h
    dsimp only
    rw [ite_eq_right (by omega)]
    by_cases hv : v ≤ 3
    · have hv' : ¬ UInt64.ofNat v > 3 := by
        rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; simp; omega
      dsimp only
      rw [ite_eq_right hv']
      rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;> rfl
    · have hlt : v < 2 ^ 64 := by have := varint_lt h; omega
      have hv' : UInt64.ofNat v > 3 := by
        rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]; simp; omega
      dsimp only
      rw [ite_eq_left hv', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]

end ProxygenH3
