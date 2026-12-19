/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped symmDiff

/-- **Equal-magnitude linear thresholds on bits are precisely the Hamming balls.**
Encode an input by its set of positive coordinates. A strict ball consists of the inputs
at distance less than a real radius from a fixed center; negative radii and radii exceeding
the dimension are allowed. An affine score accepts when it is strictly positive. A set of
inputs is such a ball exactly when it is the acceptance set of an affine score whose weights
all have the same absolute value $c\ge0$. For every center $z$ and input $x$, the inner
product of their $\pm1$ sign vectors is $n-2\,|x \mathbin{\triangle} z|$, where $n$ is the
dimension, and for every center and every $k$ the inputs at distance exactly $k$ number
$\binom nk$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.4, p. 61, which asks to characterize Hamming ball indicators
by threshold scores with equally large absolute weights. The strict form follows the book's
§5.1, p. 113, which writes a $\{0,1\}$-valued linear threshold function as
$\mathbf 1\{a_0 + a_1x_1 + \dots + a_nx_n > 0\}$. The sign-vector identity and the layer counts
about every center are proved here. -/
theorem equal_magnitude_threshold_ball {I : Type*} [Fintype I] [DecidableEq I]
    (F : Set (Finset I)) :
    let n := Fintype.card I
    let s := fun (x : Finset I) i => if i∈x then (1:ℝ) else -1
    ((∃ z : Finset I, ∃ R : ℝ, ∀ x, x∈F ↔ ((x ∆ z).card:ℝ)<R) ↔
      ∃ w : I → ℝ, ∃ t c : ℝ, 0≤c ∧ (∀ i, |w i|=c) ∧ ∀ x, x∈F ↔ 0<t+∑ i,w i*s x i) ∧
      (∀ z x : Finset I, (∑ i,s z i*s x i)=(n:ℝ)-2*(x ∆ z).card) ∧
      ∀ (z : Finset I) (k : ℕ), (univ.filter (fun x : Finset I => (x ∆ z).card=k)).card =
        n.choose k := by
  classical
  intro n s
  have dot z x : (∑ i,s z i*s x i)=(n:ℝ)-2*(x ∆ z).card := by
    have e i : s z i*s x i = 1-2*(if i∈x ∆ z then (1:ℝ) else 0) := by
      by_cases h : i∈z <;> by_cases h' : i∈x <;> norm_num [s,Finset.mem_symmDiff,h,h']
    simp_rw [e,sum_sub_distrib,← mul_sum]; simp [n]
  refine ⟨?_,dot,?_⟩
  · constructor
    · rintro ⟨z,R,h⟩; refine ⟨s z,2*R-n,1,by norm_num,fun i => ?_,?_⟩
      · by_cases hi : i∈z <;> simp [s,hi]
      · intro x; rw [h,dot]; constructor <;> intro e <;> linarith
    · rintro ⟨w,t,c,hc,eq,h⟩; let z : Finset I := univ.filter (fun i => 0≤w i)
      have sign i : w i=c*s z i := by
        by_cases wi : 0≤w i
        · simpa [s,z,wi,abs_of_nonneg wi] using eq i
        · have e := eq i; rw [abs_of_neg (lt_of_not_ge wi)] at e; simp [s,z,wi]; linarith
      have scores x : (∑ i,w i*s x i)=c*((n:ℝ)-2*(x ∆ z).card) := by
        simp_rw [sign,mul_assoc,← mul_sum,dot]
      rcases hc.eq_or_lt with rfl|pos
      · refine ⟨z,if 0<t then n+1 else 0,?_⟩; intro x; rw [h,scores]; by_cases ht : 0<t
        · have bound : ((x ∆ z).card:ℝ)<n+1 := by exact_mod_cast Nat.lt_succ_of_le (card_le_univ _)
          simp [ht,bound]
        · simp [ht]
      · refine ⟨z,(t+c*n)/(2*c),?_⟩; intro x; rw [h,scores,lt_div_iff₀ (by positivity)]
        constructor <;> intro e <;> linarith only [e]
  · intro z k; let e := (show Function.Involutive (fun x : Finset I => x ∆ z) from
      fun x => symmDiff_symmDiff_cancel_right z x).toPerm _
    have h : (univ.filter (fun x : Finset I => (x ∆ z).card=k)).map e.toEmbedding =
        (univ : Finset I).powersetCard k := by
      ext x; simp only [mem_map,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      constructor
      · rintro ⟨y,h,rfl⟩; exact h
      · intro h; exact ⟨x ∆ z,by simpa using h,symmDiff_symmDiff_cancel_right z x⟩
    simpa [n] using congrArg Finset.card h

end MathlibExt.Complexity
