/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.PositiveRelevantBasicComplete

/-!
# Tests for B⁺ completeness

The converse distributive implication on three distinct letters follows from its
validity on arbitrary Routley–Meyer frames. Derivability of `a ⟶ b` is equivalent to truth
preservation from `a` to `b` at every point of every Routley–Meyer frame on a carrier in
`Type`, under every valuation. Source: S. B. Knudstorp, *Undecidability in relevant logic*,
[§2.2](https://arxiv.org/abs/2605.29880v2).
-/

namespace MathlibExtTest.Logic.PositiveRelevantBasicComplete

open MathlibExt.Logic.PositiveRelevant

example : BasicDerives
    (.imp (.disj (.conj (.atom 0) (.atom 1)) (.conj (.atom 0) (.atom 2)))
      (.conj (.atom 0) (.disj (.atom 1) (.atom 2)))) := by
  apply basic_complete
  intro K F _
  apply (F.valid_imp_iff _ _).2
  intro V x h
  exact h.elim (fun h => ⟨h.1, Or.inl h.2⟩) (fun h => ⟨h.1, Or.inr h.2⟩)

example (a b : Formula) : BasicDerives (.imp a b) ↔
    ∀ {K : Type} (F : Frame K) (V : F.Valuation) (x : K), F.Sat V a x → F.Sat V b x := by
  constructor
  · intro h K F
    exact (F.valid_imp_iff a b).1 (F.basic_sound h)
  · intro h
    apply basic_complete
    intro K F _
    exact (F.valid_imp_iff a b).2 (h F)

end MathlibExtTest.Logic.PositiveRelevantBasicComplete
