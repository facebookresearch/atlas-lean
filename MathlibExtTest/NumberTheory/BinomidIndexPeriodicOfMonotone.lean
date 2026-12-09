/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexPeriodicOfMonotone

namespace MetaMathlibExt

-- The nonconstant prefix 0, 1 gives the alternating extension.
private theorem alternating_minimal : IsLexMinimalExtensionOf (fun i => i % 2) 2 :=
  isLexMinimalExtensionOf_periodic_of_monotoneOn (e := id) (by decide)
    (fun _ _ _ _ hab => hab)

-- A competing binomid index that agrees through index two cannot lower index three.
example (γ : ℕ → ℕ) (hγ : IsBinomidIndex γ) (hprefix : ∀ i < 3, γ i = i % 2) :
    1 ≤ γ 3 := by
  rcases alternating_minimal.2 γ hγ (fun i hi => hprefix i (hi.trans (by decide))) with
    h | ⟨j, hbefore, hj⟩
  · rw [← h]
  · have hj3 : 3 ≤ j := by
      by_contra hlt
      exact (not_lt_of_ge (hprefix j (by omega)).le) hj
    rcases eq_or_lt_of_le hj3 with rfl | hlt
    · exact (show 1 < γ 3 from hj).le
    · exact (show 1 = γ 3 from hbefore 3 hlt).le

end MetaMathlibExt
