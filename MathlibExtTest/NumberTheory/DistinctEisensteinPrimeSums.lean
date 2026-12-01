/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.DistinctEisensteinPrimeSums

namespace MathlibExt.NumberTheory.DistinctEisensteinPrimesWanted

-- The origin is represented by the empty sum.
example : ∃ S : Finset (ℕ × ℕ), (∀ w ∈ S, IsEisensteinPrimeInE w) ∧
    ∑ w ∈ S, w = (0, 0) :=
  ⟨∅, by simp, by decide⟩

-- A nonexceptional axis value at the top of the finite range: 161 = 2 + 47 + 53 + 59.
example : ∃ S : Finset (ℕ × ℕ), (∀ w ∈ S, IsEisensteinPrimeInE w) ∧
    ∑ w ∈ S, w = (161, 0) := by
  refine ⟨{(2, 0), (47, 0), (53, 0), (59, 0)}, ?_, by decide⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact isEisensteinPrimeInE_iff.mpr (by decide)

-- The first value in the range of Makowski's theorem, on the other axis.
example : ∃ S : Finset (ℕ × ℕ), (∀ w ∈ S, IsEisensteinPrimeInE w) ∧
    ∑ w ∈ S, w = (0, 162) := by
  refine ⟨{(0, 2), (0, 71), (0, 89)}, ?_, by decide⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> exact isEisensteinPrimeInE_iff.mpr (by decide)

-- The small corner includes (4, 4), with off-axis primes of norms 3 and 7.
example : ∃ S : Finset (ℕ × ℕ), (∀ w ∈ S, IsEisensteinPrimeInE w) ∧
    ∑ w ∈ S, w = (4, 4) := by
  refine ⟨{(2, 1), (2, 3)}, ?_, by decide⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> exact isEisensteinPrimeInE_iff.mpr (by decide)

-- An interior witness using primes on both axes and off the axes.
example : ∃ S : Finset (ℕ × ℕ), (∀ w ∈ S, IsEisensteinPrimeInE w) ∧
    ∑ w ∈ S, w = (15, 11) := by
  refine ⟨{(11, 0), (2, 1), (2, 3), (0, 2), (0, 5)}, ?_, by decide⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact isEisensteinPrimeInE_iff.mpr (by decide)

example (h : (15, 11) ∉ eisensteinExceptionalSet) :
    ∃ S : Finset (ℕ × ℕ), (∀ w ∈ S, IsEisensteinPrimeInE w) ∧ ∑ w ∈ S, w = (15, 11) :=
  exists_sum_distinct_eisensteinPrimes (15, 11) h

end MathlibExt.NumberTheory.DistinctEisensteinPrimesWanted
