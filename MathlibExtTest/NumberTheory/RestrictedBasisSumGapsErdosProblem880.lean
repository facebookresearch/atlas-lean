/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880
import Mathlib.Algebra.BigOperators.Fin

namespace MathlibExtTest.NumberTheory.RestrictedBasisSumGapsErdosProblem880

open MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880Wanted

private abbrev boundedGaps := MathlibExt.Combinatorics.SumsetPartitionErdosProblem741Wanted.HasBoundedGaps

-- The empty Finset is allowed, even for an empty set and order zero.
example : 0 ∈ restrictedSums (∅ : Set ℕ) 0 := by
  exact ⟨∅, by simp, by simp, by simp⟩

-- An at-most-three representation need not use exactly three elements.
example : 3 ∈ restrictedSums ({1, 2} : Set ℕ) 3 := by
  refine ⟨{1, 2}, by decide, ?_, by decide⟩
  intro a ha
  simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using ha

-- The unrestricted, padded sum uses 1 twice; no Finset can do that.
example : (∃ f : Fin 3 → ℕ, (∀ i, f i ∈ insert 0 ({1} : Set ℕ)) ∧ ∑ i, f i = 2) ∧
    2 ∉ restrictedSums ({1} : Set ℕ) 3 := by
  constructor
  · refine ⟨![1, 1, 0], ?_⟩
    decide
  · rintro ⟨S, _, hsub, hsum⟩
    have hs : S ⊆ ({1} : Finset ℕ) := by
      intro a ha
      simpa only [Finset.mem_singleton, ← Set.mem_singleton_iff] using hsub ha
    have hle : ∑ a ∈ S, a ≤ ∑ a ∈ ({1} : Finset ℕ), a :=
      Finset.sum_le_sum_of_subset hs
    simp [hsum] at hle

-- Lock the provider's half-open convention in addition to testing examples.
example (A : Set ℕ) : boundedGaps A ↔
    ∃ g : ℕ, ∀ x : ℕ, ∃ y ∈ A, x ≤ y ∧ y < x + g := Iff.rfl

-- The upper endpoint is excluded: multiples of 2 need width 2, not width 1.
example : boundedGaps {n : ℕ | n % 2 = 0} := by
  refine ⟨2, fun x ↦ ?_⟩
  by_cases h : x % 2 = 0
  · exact ⟨x, h, le_rfl, by omega⟩
  · exact ⟨x + 1, by change (x + 1) % 2 = 0; omega, by omega, by omega⟩

example : ¬ ∀ x : ℕ, ∃ y : ℕ, y % 2 = 0 ∧ x ≤ y ∧ y < x + 1 := by
  intro h
  obtain ⟨y, hy, hl, hu⟩ := h 1
  omega

private lemma counterexampleAtOrder (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Set ℕ, (insert 0 A).IsAsymptoticAddBasisOfOrder k ∧
      ¬ boundedGaps (restrictedSums A k) := by
  classical
  by_contra! h
  apply restrictedSumsBoundedGapsHighOrder_refuted
  exact ⟨k, hk, h⟩

example : ∃ A : Set ℕ, (insert 0 A).IsAsymptoticAddBasisOfOrder 3 ∧
    ¬ boundedGaps (restrictedSums A 3) := counterexampleAtOrder 3 le_rfl

example (k : ℕ) (hk : 3 ≤ k) (g : ℕ) :
    ∃ A : Set ℕ, (insert 0 A).IsAsymptoticAddBasisOfOrder k ∧
      ∃ x : ℕ, ∀ y ∈ restrictedSums A k, x ≤ y → x + g ≤ y := by
  obtain ⟨A, hA, hgap⟩ := counterexampleAtOrder k hk
  refine ⟨A, hA, ?_⟩
  classical
  by_contra! h
  apply hgap
  exact ⟨g, h⟩

end MathlibExtTest.NumberTheory.RestrictedBasisSumGapsErdosProblem880
