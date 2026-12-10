/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.IteratedAnnouncementsUndecidable

open Cslib.Epistemic.Parameterized

namespace IteratedAnnouncementsUndecidableTest

/-- `⊤` has code `0`. -/
example : (Formula.top : Formula Unit).encodeF = 0 := rfl

/-- `i = 0` with `i = 2` has code `11 * 2 + 3 + 1`. -/
example : (Formula.eqZero 2 : Formula Unit).encodeF = 26 := rfl

/-- `¬⊤` has code `11 * 0 + 1 + 1`. -/
example : (Formula.not .top : Formula Unit).encodeF = 2 := rfl

/-- Decoding inverts encoding. -/
example (φ : Formula Bool) : Formula.decodeF φ.encodeF = φ := Formula.decodeF_encodeF φ

/-- Every natural number codes a formula. -/
example (n : ℕ) : (Formula.decodeF (AP := Bool) n).encodeF = n := Formula.encodeF_decodeF n

/-- The machine encoding is `encodeF`. -/
example (φ : Formula Unit) : Encodable.encode φ = φ.encodeF := Formula.encode_eq φ

/-- Conjunction is primitive recursive for the encoding. -/
example : Primrec₂ (Formula.and : Formula Bool → Formula Bool → Formula Bool) :=
  Formula.primrec₂_and

/-- The theorem of the page. -/
example : ∃ (K : ℕ) (_ : NeZero K), (complete (Option (Fin K))).IsRegular ∧
    ¬∃ q : Formula (Option (Fin K)) → Prop, Cslib.Decidability.TM2Decidable q ∧
      ∀ φ, φ.IsClosed → (q φ ↔ ((complete (Option (Fin K))).satSet φ).Nonempty) :=
  exists_isRegular_not_tm2Decidable_satSet_nonempty

end IteratedAnnouncementsUndecidableTest
