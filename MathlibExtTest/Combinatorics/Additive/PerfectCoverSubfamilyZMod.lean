/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Additive.PerfectCoverCoordinateOrders
import MathlibExt.Combinatorics.Additive.PerfectCoverUniqueSubsetSums

namespace MetaMathlibExt

open PerfectSubsetSumCover

private def pair : Fin 2 → ZMod (2 ^ 2) := ![1, 2]

private theorem pair_perfect : IsPerfectMCover 1 pair := by
  simp only [isPerfectMCover_iff_coverCount, coverCount_eq_one_iff, ExistsUnique]
  decide

private def family : Fin 3 → ZMod (2 ^ 2) := Fin.cons 0 pair

-- A subset may include or omit the zero independently of its other entries.
private theorem family_perfect : IsPerfectMCover 2 family := by
  rw [isPerfectMCover_iff_coverCount]
  intro x
  rw [family, coverCount_cons, (isPerfectMCover_iff_coverCount _ _).mp pair_perfect x,
    (isPerfectMCover_iff_coverCount _ _).mp pair_perfect (x - 0)]

-- The four subsets of {1, 2} have sums 0, 1, 2, and 3, each exactly once.
example : IsPerfectMCover 1 (fun i : ({1, 2} : Finset (Fin 3)) => family i) := by
  simp only [isPerfectMCover_iff_coverCount, coverCount_eq_one_iff, ExistsUnique]
  decide

example : ∃ T : Finset (Fin 3), IsPerfectMCover 1 (fun i : T => family i) :=
  exists_perfectCover_subfamily_zmod family_perfect

-- At exponent zero the empty subfamily represents the only residue, using only the empty set.
example : IsPerfectMCover 1 (fun _ : (∅ : Finset (Fin 1)) => (0 : ZMod (2 ^ 0))) := by
  simp only [isPerfectMCover_iff_coverCount, coverCount_eq_one_iff, ExistsUnique]
  decide

-- Independently of the cover-count computation, the entries 2 and 1 have orders 2 and 4.
private theorem family_orders : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∃ i, addOrderOf (family i) = 2 ^ j := by
  intro j hj hj'
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact ⟨2, addOrderOf_eq_prime (p := 2) (by decide) (by decide)⟩
  · exact ⟨1, addOrderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)⟩

example : ∃ m, IsPerfectMCover m family :=
  (exists_isPerfectMCover_zmod_iff family).mpr family_orders

example : ∃ i, addOrderOf (family i) = 4 :=
  (exists_isPerfectMCover_zmod_iff family).mp ⟨2, family_perfect⟩ 2 (by decide) (by decide)

end MetaMathlibExt
