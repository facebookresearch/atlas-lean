/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexPeriodicOfMonotone

open MetaMathlibExt

-- Both sums in each greedy step for the one-term prefix (3) evaluate to 3 * k.
private theorem constThree_greedy (j : ℕ) (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) :
    (∑ _i ∈ Finset.range k, (3 : ℕ)) = 3 + ∑ _i ∈ Finset.Ico (j + 1 - k) j, (3 : ℕ) := by
  simp [Finset.sum_const, show j - (j + 1 - k) = k - 1 by omega]
  omega

-- Independently, the period-one extension of (3) is minimal by the monotone-prefix result.
example : IsLexMinimalExtensionOf (fun _ => 3) 1 := by
  exact isLexMinimalExtensionOf_periodic_of_monotoneOn (by decide) (e := fun _ => 3)
    (fun _ _ _ _ _ => le_rfl)

-- Apply the greedy criterion to the same prefix using the independently computed sums.
example : IsLexMinimalExtensionOf (fun _ => 3) 1 := by
  apply isLexMinimalExtensionOf_of_greedy (by decide)
  · intro k n hkn _
    simp [Finset.sum_const, Nat.sub_sub_self hkn]
  · intro j _ k hk hkj
    exact (constThree_greedy j k hk hkj).le
  · intro j hj
    exact ⟨1, le_rfl, hj, constThree_greedy j 1 le_rfl hj⟩
