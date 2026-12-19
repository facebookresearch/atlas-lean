/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma maxSum (v : ℕ → ℝ) (k N : ℕ) :
    (∑ S∈(range N).powersetCard (k+1),v (S.sup id))=∑ j∈range N,(j.choose k:ℝ)*v j := by
  classical
  induction N with
  | zero => rw [range_zero,powersetCard_eq_empty.mpr (by simp),sum_empty,sum_empty]
  | succ N ih =>
    conv_lhs => rw [range_add_one]
    rw [powersetCard_succ_insert (notMem_range_self),sum_union]
    · rw [ih,sum_range_succ]; congr 1
      have off T (ht : T∈(range N).powersetCard k) : N∉T :=
        fun e => notMem_range_self ((mem_powersetCard.mp ht).1 e)
      rw [sum_image (fun s hs t ht e => by
        simpa only [erase_insert (off s hs),erase_insert (off t ht)] using
          congrArg (fun T => T.erase N) e)]
      have mx T (ht : T∈(range N).powersetCard k) : (insert N T).sup id=N := by
        rw [sup_insert]; apply max_eq_left; apply Finset.sup_le; intro j hj
        exact (mem_range.mp ((mem_powersetCard.mp ht).1 hj)).le
      rw [sum_congr rfl (fun T ht => congrArg v (mx T ht))]; simp [nsmul_eq_mul]
    · apply disjoint_left.mpr; intro s hs h
      obtain ⟨t,_,rfl⟩ := mem_image.mp h
      exact notMem_range_self ((mem_powersetCard.mp hs).1 (mem_insert_self ..))

/-- **Uniform-subset mean maxima determine the ordered scores of a finite population.**
Give $N$ ranked labels real scores. For each sample size from one through $N$, observe
the mean score of the largest sampled rank, drawing a uniform subset without replacement.
For nondecreasing scores this is the expected sample maximum, also when scores tie.
At size $k+1$, the score at zero-based rank $j$ occurs with multiplicity $\binom jk$.
Two ranked populations give identical means at every nonzero size exactly when all
scores at ranks below $N$ agree. No assumption about scores beyond those ranks is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about three sampling schemes, one using
uniform Hamming layers. Recovery of finite population scores from layerwise mean maxima is
proved here. -/
theorem layer_mean_max_inverse (N : ℕ) (v w : ℕ → ℝ) :
    let M := fun (f : ℕ → ℝ) k => (∑ S∈(range N).powersetCard (k+1),f (S.sup id))/(N.choose (k+1):ℝ)
    (∀ k<N,M v k*(N.choose (k+1):ℝ)=∑ j∈range N,(j.choose k:ℝ)*v j) ∧
      ((∀ k<N,M v k=M w k) ↔ ∀ j<N,v j=w j) := by
  intro M
  have form f k (hk : k<N) : M f k*(N.choose (k+1):ℝ)=∑ j∈range N,(j.choose k:ℝ)*f j := by
    dsimp only [M]; rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'),maxSum]
  refine ⟨form v,⟨?_,?_⟩⟩
  · intro same j hj
    have descend t : ∀ j<N,N-j=t → v j=w j := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro j hj eq
        have e := congrArg (·*(N.choose (j+1):ℝ)) (same j hj)
        rw [form v j hj,form w j hj] at e; have z := sub_eq_zero.mpr e
        rw [←sum_sub_distrib,sum_eq_single j] at z
        · simpa only [Nat.choose_self,Nat.cast_one,one_mul,sub_eq_zero] using z
        · intro i hi ne; rcases lt_or_gt_of_ne ne with lt|gt
          · simp [Nat.choose_eq_zero_of_lt lt]
          · rw [ih (N-i) (by have := mem_range.mp hi; omega) i (mem_range.mp hi) rfl,sub_self]
        · exact fun no => (no (mem_range.mpr hj)).elim
    exact descend _ j hj rfl
  · intro eq k hk
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne' : (N.choose (k+1):ℝ)≠0)
    rw [form v k hk,form w k hk]; apply sum_congr rfl; intro j hj; rw [eq j (mem_range.mp hj)]

end MathlibExt.Probability
