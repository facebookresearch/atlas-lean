/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ThueMorseReducedComplexity

open MathlibExt.Combinatorics.ReducedComplexitiesWanted MetaMathlibExt
open scoped BigOperators

private theorem double_change (i : ℕ) :
    (if thueMorse (2 * i) = thueMorse (2 * i + 1) then (0 : ℕ) else 1) = 1 := by
  rw [thueMorse_double, thueMorse_double_add_one]
  cases thueMorse i <;> decide

-- Length one has no edges. Length two has both an equal pair (11) and an unequal pair (01).
example : rhoRed thueMorse 1 = 2 := by
  rw [rhoRed_thueMorse_eq_twice_ncard 0]
  simp

private theorem short_counts : rhoRed thueMorse 2 = 4 ∧ rhoRed thueMorse 3 = 4 := by
  have sameAtOne : thueMorse 1 = thueMorse 2 := by
    rw [show 2 = 2 * 1 by decide, thueMorse_double]
  have oneEdge : (Set.range fun i : ℕ => if thueMorse i = thueMorse (i + 1) then 0 else 1) =
      ({0, 1} : Set ℕ) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      change (if thueMorse i = thueMorse (i + 1) then 0 else 1) ∈ ({0, 1} : Set ℕ)
      split <;> simp
    · intro ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact ⟨1, by simp [sameAtOne]⟩
      · exact ⟨0, double_change 0⟩
  -- Of two successive edges, one starts at an even position. The factors 011 and 101
  -- witness the two attainable counts, independently of the odd-length recurrence.
  let c (i : ℕ) : ℕ := if thueMorse i = thueMorse (i + 1) then 0 else 1
  have hc (i : ℕ) : c i = 0 ∨ c i = 1 := by
    dsimp [c]
    split <;> simp
  have twoEdges : (Set.range fun i : ℕ => c i + c (i + 1)) = ({1, 2} : Set ℕ) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have he (j : ℕ) : c (2 * j) = 1 := double_change j
      obtain heven | hodd : i = 2 * (i / 2) ∨ i + 1 = 2 * (i / 2 + 1) := by omega
      · have h := he (i / 2)
        rw [← heven] at h
        rcases hc (i + 1) with hc' | hc' <;> omega
      · have h := he (i / 2 + 1)
        rw [← hodd] at h
        rcases hc i with hc' | hc' <;> omega
    · intro ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · refine ⟨0, ?_⟩
        change c 0 + c 1 = 1
        rw [show c 0 = 1 from double_change 0, show c 1 = 0 by simp [c, sameAtOne]]
      · refine ⟨2, ?_⟩
        have h : thueMorse 3 ≠ thueMorse 4 := by
          rw [show 3 = 2 * 1 + 1 by decide, show 4 = 2 * 2 by decide,
            thueMorse_double_add_one, thueMorse_double, ← sameAtOne]
          cases thueMorse 1 <;> decide
        change c 2 + (if thueMorse 3 = thueMorse 4 then 0 else 1) = 2
        rw [show c 2 = 1 from double_change 1]
        simp [h]
  constructor
  · rw [rhoRed_thueMorse_eq_twice_ncard 1]
    simp only [Finset.sum_range_one, Nat.add_zero, oneEdge]
    rw [Set.ncard_pair (by decide)]
  · rw [rhoRed_thueMorse_eq_twice_ncard 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.zero_add, Nat.add_zero]
    change 2 * (Set.range fun i : ℕ => c i + c (i + 1)).ncard = 4
    rw [twoEdges, Set.ncard_pair (by decide)]

example : rhoRed thueMorse 3 = rhoRed thueMorse 2 :=
  short_counts.2.trans short_counts.1.symm

-- The public recurrence is also available as a rewrite in clients.
example : rhoRed thueMorse 3 = rhoRed thueMorse 2 :=
  rhoRed_thueMorse_odd 3 ⟨1, by decide⟩
