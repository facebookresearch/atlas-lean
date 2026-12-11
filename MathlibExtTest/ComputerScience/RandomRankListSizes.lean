/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.RandomRankListSizes
import MathlibExt.Probability.Distributions.Hypergeometric
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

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

namespace ConditionalRankTests

open Finset SimpleGraph.AsymmetricPaletteSparsification

-- Among the 24 permutations with π(0)=2, the numbers having exactly 0, 1, or 2 of
-- {1,2} before 0 are 4, 16, and 4: this is sampling two ranks without replacement.
private def slice (r k : Fin 5) := (univ.filter (fun π : Equiv.Perm (Fin 5) ↦ π 0 = r ∧
  (({1, 2} : Finset (Fin 5)).filter fun i ↦ π i < r).card = k.val)).card

example : slice 2 0 = 4 ∧ slice 2 1 = 16 ∧ slice 2 2 = 4 := by decide
example : slice 0 0 = 24 ∧ slice 4 2 = 24 := by decide

-- Check all possible atom counts against the library's hypergeometric mass function.
example (k : Fin 5) : (slice 2 k : ℝ) / 24 = ProbabilityTheory.hypergeometricReal 4 2 2 k := by
  have counts : slice 2 0 = 4 ∧ slice 2 1 = 16 ∧ slice 2 2 = 4 ∧
      slice 2 3 = 0 ∧ slice 2 4 = 0 := by decide
  fin_cases k <;> norm_num [ProbabilityTheory.hypergeometricReal, counts.1, counts.2.1,
    counts.2.2.1, counts.2.2.2.1, counts.2.2.2.2, Nat.choose]

-- The middle-rank mass below one is 1/6. Compare the conditional count itself, not
-- its joint mass 4/120, against the general finite exponential inequality.
example : (1 / 6 : ℝ) ≤ Real.exp (Real.log 2 - 2 / 5) := by
  have h := conditional_predecessor_tail (n := 5) 0 2 {1,2} (by decide) 1
  have eq : (univ.filter fun π : Equiv.Perm (Fin 5) ↦ π 0 = 2 ∧
      ((({1,2} : Finset (Fin 5)).filter fun i ↦ π i < 2).card : ℝ) < 1) =
      univ.filter fun π : Equiv.Perm (Fin 5) ↦ π 0 = 2 ∧
        (({1,2} : Finset (Fin 5)).filter fun i ↦ π i < 2).card = 0 := by
    ext π; simp only [mem_filter, mem_univ, true_and]; norm_cast; omega
  rw [eq, show (univ.filter (fun π : Equiv.Perm (Fin 5) ↦ π 0 = 2)).card = 24 by decide] at h
  change (slice 2 0 : ℝ) / 24 ≤ _ at h
  rw [show slice 2 0 = 4 by decide] at h
  norm_num at h ⊢; linarith

-- At n=1024, conditioning on one-based rank 600 is in the stated regime for degree 512.
-- In the balanced complete bipartite graph both a bad and a good permutation really exist.
private def halves : SimpleGraph (Fin 1024) :=
  SimpleGraph.fromRel (fun i j ↦ (i.val < 512) ∧ (512 ≤ j.val))

private instance : DecidableRel halves.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∨ _)))

private theorem neighborhood : halves.neighborFinset 0 = Finset.Ici (512 : Fin 1024) := by
  ext i
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_Ici]
  rw [halves, SimpleGraph.fromRel_adj]
  change (0 ≠ i ∧ ((0 < 512 ∧ 512 ≤ i.val) ∨ (i.val < 512 ∧ 512 ≤ 0))) ↔ 512 ≤ i.val
  constructor
  · omega
  · intro h
    refine ⟨?_, Or.inl ⟨by decide, h⟩⟩
    rintro rfl; contradiction

private theorem degree_halves : halves.degree 0 = 512 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborhood, Fin.card_Ici]; decide

example :
    ((univ.filter fun π : Equiv.Perm (Fin 1024) ↦ π 0 = 599 ∧
      (((halves.neighborFinset 0).filter fun i ↦ π i < π 0).card : ℝ) < 150).card : ℝ) /
      ((univ.filter fun π : Equiv.Perm (Fin 1024) ↦ π 0 = 599).card : ℝ) ≤
        (1024 : ℝ) ^ (-(2.4 : ℝ)) := by
  have hlog : Real.log 1024 < 7 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
  have h := SimpleGraph.backDegree_tail_of_four_le 1024 (by decide) halves 0 599 (by
    rw [degree_halves]; norm_num; linarith)
  rw [degree_halves] at h
  have cutoff : (512 : ℝ) * (((599 : Fin 1024).val : ℝ) + 1) / (2 * (1024 : ℝ)) = 150 := by
    norm_num
  exact (by simpa only [Nat.cast_ofNat, cutoff] using h)

-- Swapping ranks 0 and 599 gives just 88 preceding neighbors. Translating all ranks by
-- 599 modulo 1024 puts all 512 neighbors first, at exactly the same rank of vertex 0.
set_option maxRecDepth 8192 in
example :
    let bad := Equiv.swap (0 : Fin 1024) 599
    let good := Equiv.addRight (599 : Fin 1024)
    bad 0 = 599 ∧ good 0 = 599 ∧
      ((halves.neighborFinset 0).filter fun i ↦ bad i < 599).card = 88 ∧
      ((halves.neighborFinset 0).filter fun i ↦ good i < 599).card = 512 := by
  rw [neighborhood]
  decide

end ConditionalRankTests
