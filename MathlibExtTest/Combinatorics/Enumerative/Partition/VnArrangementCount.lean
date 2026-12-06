/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.VnArrangementCount

/-! # Boundary cases and an insertion with two distinct permitted predecessors -/

open MetaMathlibExt Finset

-- With k = 0 there is only the weakly decreasing ordering, even with missing letters.
example (t : ℕ) (b : ℕ → ℕ) :
    vnArrangementCount 0 (∑ i ∈ range (t + 1), Multiset.replicate (b i) (i : ℤ)) = 1 := by
  simpa using vnArrangementCount_eq_multinomial_mul_prod t 0 (Nat.zero_le t) b

-- The empty word counts once, not zero times.
example : vnArrangementCount 2 0 = 1 := by
  simpa [Nat.multinomial] using vnArrangementCount_eq_multinomial_mul_prod 2 2 le_rfl (fun _ => 0)

-- When k = t all six distinct orderings of two 0s and two 2s are allowed.
example : vnArrangementCount 2 {0, 0, 2, 2} = 6 := by
  let b : ℕ → ℕ := fun i => if i = 1 then 0 else 2
  have h := vnArrangementCount_eq_multinomial_mul_prod 2 2 le_rfl b
  rw [show (∑ i ∈ range (2 + 1), Multiset.replicate (b i) (i : ℤ)) = {0, 0, 2, 2} by
    decide +kernel] at h
  exact h.trans (by decide +kernel)

private def sample : ℕ → ℕ
  | 0 | 1 | 2 => 1
  | 3 => 2
  | _ => 0

-- For k = 2 the two copies of 3 can go at the start or after 1 or 2, but not after 0.
example : vnArrangementCount 2 {0, 1, 2, 3, 3} = 36 := by
  have h := vnArrangementCount_eq_multinomial_mul_prod 3 2 (by decide) sample
  rw [show (∑ i ∈ range (3 + 1), Multiset.replicate (sample i) (i : ℤ)) = {0, 1, 2, 3, 3} by
    decide +kernel] at h
  exact h.trans (by decide +kernel)

-- With only 0 and 3 present, a gap wider than k forces both copies of 3 to the start.
example : vnArrangementCount 2 {0, 3, 3} = 1 := by
  let b : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 3 then 2 else 0
  have h := vnArrangementCount_eq_multinomial_mul_prod 3 2 (by decide) b
  rw [show (∑ i ∈ range (3 + 1), Multiset.replicate (b i) (i : ℤ)) = {0, 3, 3} by
    decide +kernel] at h
  exact h.trans (by decide +kernel)
