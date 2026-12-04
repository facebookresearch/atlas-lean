/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MeteredParkingSubTwo

/-! # Tests for `MathlibExt.Combinatorics.Enumerative.MeteredParkingSubTwo` -/

namespace MathlibExtTest.Combinatorics.Enumerative.MeteredParkingSubTwo

open MetaMathlibExt

-- Positive test at `m = n + 1` (`m = 3, n = 2, k = 2, j = 0`): `![1, 0, 1]` parks.
example : IsMeteredParkingFunction 1 (![1, 0, 1] : Fin 3 → Fin 2) := by
  have h := isMeteredParkingFunction_sub_two_iff (m := 3) (n := 2) (k := 2) (j := 0)
    (by decide) (by decide) (![1, 0, 1] : Fin 3 → Fin 2) (by decide) (by decide)
    (Or.inl ⟨rfl, rfl⟩)
  exact h.mpr (by decide)

-- Negative test at `m = n + 1`: `![0, 0, 1]` fails because `f 2 > f 0`.
example : ¬ IsMeteredParkingFunction 1 (![0, 0, 1] : Fin 3 → Fin 2) := by
  have h := isMeteredParkingFunction_sub_two_iff (m := 3) (n := 2) (k := 2) (j := 0)
    (by decide) (by decide) (![0, 0, 1] : Fin 3 → Fin 2) (by decide) (by decide)
    (Or.inl ⟨rfl, rfl⟩)
  intro hf
  exact absurd (h.mp hf) (by decide)

-- Positive test for `m ≤ n` (`m = 4, n = 5, k = 4, j = 2`) in the `f 0 < j` regime.
example : IsMeteredParkingFunction 2 (![1, 2, 4, 3] : Fin 4 → Fin 5) := by
  have h := isMeteredParkingFunction_sub_two_iff (m := 4) (n := 5) (k := 4) (j := 2)
    (by decide) (by decide) (![1, 2, 4, 3] : Fin 4 → Fin 5) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide, ![2], by decide, by decide⟩)
  exact h.mpr (by decide)

-- Negative test for `m ≤ n` in the `f 0 < j` regime: `f 3 = 4` exceeds `k - 1 = 3`.
example : ¬ IsMeteredParkingFunction 2 (![1, 2, 4, 4] : Fin 4 → Fin 5) := by
  have h := isMeteredParkingFunction_sub_two_iff (m := 4) (n := 5) (k := 4) (j := 2)
    (by decide) (by decide) (![1, 2, 4, 4] : Fin 4 → Fin 5) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide, ![2], by decide, by decide⟩)
  intro hf
  exact absurd (h.mp hf) (by decide)

-- Positive test for `m ≤ n` in the `j ≤ f 0 < k` regime: `f 3 ≤ f 0`.
example : IsMeteredParkingFunction 2 (![2, 2, 4, 2] : Fin 4 → Fin 5) := by
  have h := isMeteredParkingFunction_sub_two_iff (m := 4) (n := 5) (k := 4) (j := 2)
    (by decide) (by decide) (![2, 2, 4, 2] : Fin 4 → Fin 5) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide, ![2], by decide, by decide⟩)
  exact h.mpr (by decide)

-- Negative test for `m ≤ n` in the `j ≤ f 0 < k` regime: `f 3 = 3 > f 0 = 2` fails.
example : ¬ IsMeteredParkingFunction 2 (![2, 2, 4, 3] : Fin 4 → Fin 5) := by
  have h := isMeteredParkingFunction_sub_two_iff (m := 4) (n := 5) (k := 4) (j := 2)
    (by decide) (by decide) (![2, 2, 4, 3] : Fin 4 → Fin 5) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide, ![2], by decide, by decide⟩)
  intro hf
  exact absurd (h.mp hf) (by decide)

-- Closed-form counts matching `meteredParkingCount_sub_two` at `m = 3, n = 2`,
-- `m = 3, n = 3`, and `m = 4, n = 3`.
example : meteredParkingCount 1 3 2 = 4 :=
  (meteredParkingCount_sub_two (m := 3) (n := 2) (by decide) (by decide)).trans (by decide)

example : meteredParkingCount 1 3 3 = 21 :=
  (meteredParkingCount_sub_two (m := 3) (n := 3) (by decide) (by decide)).trans (by decide)

example : meteredParkingCount 2 4 3 = 27 :=
  (meteredParkingCount_sub_two (m := 4) (n := 3) (by decide) (by decide)).trans (by decide)

end MathlibExtTest.Combinatorics.Enumerative.MeteredParkingSubTwo
