/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MyhillIsomorphism

/-! # Tests for Myhill's isomorphism theorem -/

namespace CSLibExtTest.Computability.MyhillIsomorphism

open Cslib.Decidability

/-- Successor is a one-one reduction in both directions between the parity classes, but
it misses zero. The resulting computable bijection still has a preimage of zero. -/
example : ∃ h : ℕ → ℕ, Computable h ∧ Function.Bijective h ∧
    (∀ n, n % 2 = 0 ↔ h n % 2 = 1) ∧ ∃ n, h n = 0 ∧ n % 2 = 1 := by
  have hr : OneOneEquiv (fun n : ℕ => n % 2 = 0) (fun n : ℕ => n % 2 = 1) := by
    constructor <;> refine ⟨Nat.succ, Primrec.succ.to_comp, Nat.succ_injective, ?_⟩ <;>
      intro n <;> omega
  obtain ⟨h, hc, hb, hh⟩ := oneOneEquiv_to_recursiveIsomorphic hr
  obtain ⟨n, hn⟩ := hb.2 0
  exact ⟨h, hc, hb, hh, n, hn, by have hh' := hh n; rw [hn] at hh'; omega⟩

end CSLibExtTest.Computability.MyhillIsomorphism
