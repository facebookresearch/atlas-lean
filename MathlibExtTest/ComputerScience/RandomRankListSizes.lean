/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.RandomRankListSizes

/-!
# Tests for random-rank list size bounds

For complete graphs of every sufficiently large size, the bounds control the
average list size of a permutation, the expected total on any vertex subset,
and the expected sum of products with vertices distinct from a fixed vertex.

Source: Sepehr Assadi and Helia Yazdanyar, *Simple Sublinear Algorithms for
(Delta+1) Vertex Coloring via Asymmetric Palette Sparsification*, SOSA 2025;
TheoretiCS 5 (2026), Article 3, arXiv:2502.17629, Lemma 3.2 (List sizes).
-/

namespace MathlibExtTest.ComputerScience.RandomRankListSizes

open scoped BigOperators
open SimpleGraph.AsymmetricPaletteSparsification

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ π : Equiv.Perm (Fin n),
      (∑ v : Fin n, (listSize (⊤ : SimpleGraph (Fin n)) π v : ℝ)) / n ≤
        C * Real.log (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, N, hN, h⟩ := listSize_bounds
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn π
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < N) hn)
  apply (div_le_iff₀ hnpos).mpr
  simpa only [mul_assoc, mul_comm (n : ℝ) (Real.log (n : ℝ) ^ 2)] using (h n hn ⊤).1 π

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ s : Finset (Fin n),
      (𝔼 π : Equiv.Perm (Fin n),
        ∑ v ∈ s, (listSize (⊤ : SimpleGraph (Fin n)) π v : ℝ)) ≤
          (s.card : ℝ) * (C * Real.log (n : ℝ) ^ 2) := by
  classical
  obtain ⟨C, hC, N, hN, h⟩ := listSize_bounds
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn s
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _v ∈ s, C * Real.log (n : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun v _ => (h n hn ⊤).2.1 v)
    _ = _ := by simp

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ u : Fin n,
      (𝔼 π : Equiv.Perm (Fin n),
        ∑ v ∈ Finset.univ.erase u,
          (listSize (⊤ : SimpleGraph (Fin n)) π u : ℝ) *
            (listSize (⊤ : SimpleGraph (Fin n)) π v : ℝ)) ≤
          ((n : ℝ) - 1) * (C * Real.log (n : ℝ) ^ 4) := by
  classical
  obtain ⟨C, hC, N, hN, h⟩ := listSize_bounds
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn u
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _v ∈ Finset.univ.erase u, C * Real.log (n : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro v hv
      exact (h n hn ⊤).2.2 u v (Finset.mem_erase.mp hv).1.symm
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

end MathlibExtTest.ComputerScience.RandomRankListSizes
