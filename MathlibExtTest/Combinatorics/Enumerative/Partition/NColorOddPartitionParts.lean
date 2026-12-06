/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartitionParts
meta import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

namespace MetaMathlibExt

open Finset

-- At size two, the only all-odd partition is two copies of the size-one part.
private theorem oddPartitionParts_two :
    (∑ s ∈ (nColorPartitions 2).filter (fun s => ∀ p ∈ s, Odd p.1), s.card) = 2 := by
  rw [nColorPartitions_card_small.2.2.2.2]
  decide +kernel

-- Compute the reference weights using only Mathlib's divisors of a prime power.
private theorem oddDivisorSum_two_pow (e : ℕ) :
    ∑ d ∈ (2 ^ e : ℕ).divisors.filter Odd, d = 1 := by
  have h : (2 ^ e : ℕ).divisors.filter Odd = {1} := by
    ext d
    simp only [mem_filter, mem_singleton, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hodd⟩
      obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      cases j with
      | zero => rfl
      | succ j =>
        exact ((Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero j)))).elim
    · rintro rfl
      exact ⟨⟨one_dvd _, pow_ne_zero _ (by decide)⟩, odd_one⟩
  rw [h, sum_singleton]

private def convolutionAtTwo (weight : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Icc 1 2, weight k * ((nColorPartitions (2 - k)).filter fun s => ∀ p ∈ s, Odd p.1).card

-- The empty partition and the singleton of size one each contribute one to the reference sum.
example : convolutionAtTwo (fun k => ∑ d ∈ k.divisors.filter Odd, d) = 2 := by
  have hzero : nColorPartitions 0 = {0} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr ((mem_nColorPartitions _ _).mpr (by decide +kernel))
    · rw [card_singleton, nColorPartitions_card_small.1]
  have hone : nColorPartitions 1 = {{(1, 1)}} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr ((mem_nColorPartitions _ _).mpr (by decide +kernel))
    · rw [card_singleton, nColorPartitions_card_small.2.1]
  have hs₁ : ∑ d ∈ (1 : ℕ).divisors.filter Odd, d = 1 := oddDivisorSum_two_pow 0
  have hs₂ : ∑ d ∈ (2 : ℕ).divisors.filter Odd, d = 1 := oddDivisorSum_two_pow 1
  have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide +kernel
  rw [convolutionAtTwo, hIcc, sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
  simp only [Nat.reduceSub, hzero, hone, hs₁, hs₂]
  decide +kernel

-- Compare the executable public API to the reference without unfolding imported definitions.
#guard convolutionAtTwo sigmaOdd == convolutionAtTwo (fun k => ∑ d ∈ k.divisors.filter Odd, d)

-- The client recovers the same total on the divisor-sum side.
example : (∑ k ∈ Icc 1 2, sigmaOdd k *
    ((nColorPartitions (2 - k)).filter fun s => ∀ p ∈ s, Odd p.1).card) = 2 := by
  rw [← nColor_oddPartitionParts_eq_sum_sigmaOdd 2 (by decide), oddPartitionParts_two]

end MetaMathlibExt
