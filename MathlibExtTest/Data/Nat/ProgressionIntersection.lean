/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.ProgressionIntersection
import Mathlib.Order.Interval.Finset.Nat

/-! # Tests for intersections of natural arithmetic progressions -/

open MetaMathlibExt

-- The first two progressions meet at 22, which misses the progression through 16 and 2.
-- Its first common term is 142, and there are common terms beyond every bound.
example (N : ℕ) : ∃ x > N, (∃ i : ℕ, x = 4 + 6 * i) ∧ (∃ j : ℕ, x = 2 + 10 * j) ∧
    ∃ k : ℕ, x = 2 + 14 * k := by
  have h := natProgression_inter_infinite 4 2 6 10 16 2 (by decide) (by decide)
    ⟨2, rfl⟩ ⟨0, rfl⟩ ⟨22, ⟨3, rfl⟩, ⟨2, rfl⟩⟩ (by decide)
  obtain ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃⟩, hx⟩ := h.exists_gt N
  exact ⟨x, hx, hx₁, hx₂, hx₃⟩

-- Starting at zero with a unit gap makes the third progression all of ℕ.
example : {x : ℕ | 3 ∣ x ∧ x % 4 = 1}.Infinite := by
  have h := natProgression_inter_infinite 0 1 3 4 0 1 (by decide) (by decide)
    ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨9, ⟨3, rfl⟩, ⟨2, rfl⟩⟩ (by decide)
  refine h.mono ?_
  rintro x ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, _⟩
  exact ⟨⟨i, by simpa only [Nat.zero_add] using hi⟩, by simp [hj, Nat.add_mul_mod_self_left]⟩

-- The gcd is 2, the common difference is 12, and the first common term is 10.
example :
    ({x | ∃ i : ℕ, x = 2 + 4 * i} ∩ {x | ∃ j : ℕ, x = 4 + 6 * j} : Set ℕ).Nonempty ∧
      ((Nat.gcd 4 6 : ℕ) : ℤ) ∣ (2 : ℤ) - 4 ∧ Nat.lcm 4 6 = 12 :=
  ⟨⟨10, ⟨2, rfl⟩, ⟨1, rfl⟩⟩, by decide, by decide⟩

example :
    ({x | ∃ i : ℕ, x = 2 + 4 * i} ∩ {x | ∃ j : ℕ, x = 4 + 6 * j} : Set ℕ) =
      {x | ∃ k : ℕ, x = 10 + 12 * k} := by
  ext x
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hj' : j % 2 = 1 := by omega
    exact ⟨j / 2, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨2 + 3 * k, by omega⟩, ⟨1 + 2 * k, by omega⟩⟩

-- The even and odd progressions are disjoint, and 2 does not divide their starting gap.
example :
    ({x | ∃ i : ℕ, x = 0 + 2 * i} ∩ {x | ∃ j : ℕ, x = 1 + 2 * j} : Set ℕ) = ∅ ∧
      ¬ ((Nat.gcd 2 2 : ℕ) : ℤ) ∣ (0 : ℤ) - 1 := by
  refine ⟨?_, by decide⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  omega

-- A client can obtain the progression form from the divisible starting gap alone.
example :
    ∃ a : ℕ, ({x | ∃ i : ℕ, x = 2 + 4 * i} ∩ {x | ∃ j : ℕ, x = 4 + 6 * j} : Set ℕ) =
      {x | ∃ k : ℕ, x = a + 12 * k} := by
  have h := natProgression_inter 2 4 4 6 (by decide) (by decide)
  simpa only [show Nat.lcm 4 6 = 12 by decide] using h.2 (h.1.mpr (by decide))
