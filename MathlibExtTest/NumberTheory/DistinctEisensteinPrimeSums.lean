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

-- The first two entries decrease, so this example does not fit the monotone prime-chain helper.
private def swappedFirstPair : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | n + 2 => n + 4

example : ∃ S : Finset (ℕ × ℕ),
    ↑S ⊆ (Set.range (fun n => (swappedFirstPair n, 0)) ∪
      {z | 1 ≤ z.1 ∧ z.1 ≤ 3 ∧ z.2 = 7} : Set (ℕ × ℕ)) ∧
      ∑ z ∈ S, z = (10, 7) := by
  let H : Set (ℕ × ℕ) := Set.range (fun n => (swappedFirstPair n, 0)) ∪
    {z | 1 ≤ z.1 ∧ z.1 ≤ 3 ∧ z.2 = 7}
  have hinj : Function.Injective swappedFirstPair := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals simp [swappedFirstPair] at hij ⊢
    exact hij
  have hpos (i : ℕ) : 0 < swappedFirstPair i := by
    rcases i with _ | _ | i <;> simp [swappedFirstPair]
  have hdouble (i : ℕ) : swappedFirstPair (i + 1) ≤ 2 * swappedFirstPair i := by
    rcases i with _ | _ | i
    all_goals simp [swappedFirstPair]
    omega
  have haxis (i : ℕ) : (swappedFirstPair i, 0) ∈ H := Or.inl ⟨i, rfl⟩
  have hseed (m : ℕ) (hm : 0 < m) (hle : m ≤ 0 + swappedFirstPair 0) :
      ∃ S : Finset (ℕ × ℕ), (↑S ⊆ H \ Set.range (fun n => (swappedFirstPair n, 0))) ∧
        ∑ z ∈ S, z = (m, 7) := by
    refine ⟨{(m, 7)}, ?_, by simp⟩
    intro z hz
    have hz' : z = (m, 7) := Finset.mem_singleton.mp hz
    subst z
    simp only [zero_add, swappedFirstPair] at hle
    refine ⟨Or.inr ⟨hm, hle, rfl⟩, ?_⟩
    rintro ⟨n, hn⟩
    exact (by decide : (0 : ℕ) ≠ 7) (congrArg Prod.snd hn)
  exact sum_distinct_of_doubling_seq_real H swappedFirstPair hinj hpos hdouble
    haxis 0 7 hseed 10 (by decide)

-- The only off-axis seed is (4, 3); the chain starts at (0, 1).
private def verticalChain : Set (ℕ × ℕ) :=
  Set.range (fun n : ℕ => (0, n + 1)) ∪ {(4, 3)}

private lemma vertical_seed (m : ℕ) (hm : 2 < m) (hle : m ≤ 2 + (0 + 1)) :
    ∃ S : Finset (ℕ × ℕ),
      (↑S ⊆ verticalChain \ Set.range (fun n : ℕ => (0, n + 1))) ∧
        ∑ z ∈ S, z = (4, m) := by
  have h : m = 3 := by omega
  subst m
  refine ⟨{(4, 3)}, ?_, by simp⟩
  intro z hz
  have hz' : z = (4, 3) := Finset.mem_singleton.mp hz
  subst z
  refine ⟨Or.inr rfl, ?_⟩
  rintro ⟨n, hn⟩
  exact (by decide : (0 : ℕ) ≠ 4) (congrArg Prod.fst hn)

-- Independently check a sum beyond the seed interval, using two distinct chain terms.
example : ∃ S : Finset (ℕ × ℕ), ↑S ⊆ verticalChain ∧ ∑ z ∈ S, z = (4, 6) := by
  refine ⟨{(4, 3), (0, 1), (0, 2)}, ?_, by decide⟩
  intro z hz
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩

example : ∃ S : Finset (ℕ × ℕ), ↑S ⊆ verticalChain ∧ ∑ z ∈ S, z = (4, 6) := by
  exact sum_distinct_of_doubling_seq_omega verticalChain (· + 1)
    (fun _ _ h => Nat.add_right_cancel h) (fun _ => Nat.succ_pos _)
    (fun n => by omega) (fun n => Or.inl ⟨n, rfl⟩) 4 2 vertical_seed 6 (by decide)

end MathlibExt.NumberTheory.DistinctEisensteinPrimesWanted
