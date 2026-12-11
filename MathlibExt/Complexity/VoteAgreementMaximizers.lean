/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Voting agreement and the extremal property of majority.**
Let the votes be independent fair signs and let a deterministic two-candidate rule return
one sign. The expected number of votes for the outcome is half the electorate size plus
half the sum of the singleton Fourier coefficients. This sum is at most the expected
absolute sum of votes. A rule attains the bound exactly when it chooses the majority on
every nontied input; each tie may be decided arbitrarily.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.32 and equation (2.3), p. 50; first assertion of Theorem
2.33, p. 51. -/
theorem vote_agreement_maximizers {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) :
    let score := fun x : BoolCube n => ∑ i, cubeVal (x i)
    let L := ∑ i : Fin n, boolFourierCoeff n f {i}
    let votes := fun x => ((univ.filter fun i => cubeVal (x i) = f x).card : ℝ)
    (𝔼 x, votes x) = (n+L)/2 ∧ L ≤ (𝔼 x, |score x|) ∧
      (L = (𝔼 x, |score x|) ↔ ∀ x, (0 < score x → f x = 1) ∧ (score x < 0 → f x = -1)) := by
  classical
  intro score L votes
  have dot : (𝔼 x, f x*score x)=L := by
    simp only [L,score,mul_sum,expect_sum_comm,boolFourierCoeff_eq_expect,cubeChi,prod_singleton]
  have count x : votes x = (n+f x*score x)/2 := by
    have bit i : (if cubeVal (x i)=f x then (1:ℝ) else 0)=(1+f x*cubeVal (x i))/2 := by
      cases b : x i <;> rcases sg x with v|v <;> norm_num [b,v,cubeVal]
    dsimp only [votes,score]; rw [card_filter]; push_cast
    simp only [bit, ← sum_div,sum_add_distrib,
      ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have le x : f x*score x≤|score x| := by rcases sg x with h|h <;> simp [h,le_abs_self,neg_le_abs]
  refine ⟨?_,dot ▸ expect_le_expect (fun x _ => le x),?_⟩
  · simp only [count, ← expect_div,expect_add_distrib,Fintype.expect_const,dot]
  · constructor
    · intro tight x
      have H : (𝔼 y, (|score y|-f y*score y))=0 := by rw [expect_sub_distrib,dot,tight,sub_self]
      have z := (expect_eq_zero_iff_of_nonneg (s := univ) (fun y _ =>
        sub_nonneg.mpr (le y))).mp H x (mem_univ _)
      constructor
      · intro pos; rcases sg x with s|s
        · exact s
        · rw [s,abs_of_pos pos,neg_one_mul] at z; linarith
      · intro neg; rcases sg x with s|s
        · rw [s,abs_of_neg neg,one_mul] at z; linarith
        · exact s
    · intro h; rw [← dot]; apply expect_congr rfl; intro x _
      rcases lt_trichotomy (score x) 0 with v|v|v
      · rw [(h x).2 v,abs_of_neg v,neg_one_mul]
      · simp [v]
      · rw [(h x).1 v,abs_of_pos v,one_mul]

end BooleanCube
