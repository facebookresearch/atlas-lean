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

/-- **The sign and zero set of a Walsh polynomial describe its exposed moment face.**
For weights on a finite frequency band, let $P$ be their Walsh polynomial. The largest
weighted sum of matching coefficients over $|g|\le1$ is $\mathbb E|P|$. A bounded table
attains it exactly when it is $+1$ wherever $P>0$ and $-1$ wherever $P<0$. Values on the
zeros of $P$ are free; thus the maximizing table is unique exactly for a tie-free polynomial.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §5.1: the proof of Theorem 5.1 (p. 114) bounds
$g(x)\ell(x)\le|\ell(x)|$ for a $\pm1$-valued $g$, with equality exactly when
$g(x)=\operatorname{sgn}\ell(x)$ at points where $\ell(x)\ne0$; the proofs of Theorems 5.9 and
5.10 (p. 116) give $\mathbb E|p| = \mathbb E[\operatorname{sgn}(p)\,p]
= \sum_S \widehat{\operatorname{sgn}(p)}(S)\,\hat p(S)$, Theorem 5.10 for a polynomial over
an arbitrary collection of monomials; Theorem 5.8 (p. 116) states the resulting uniqueness for
degree-bounded polynomial threshold functions. That values on the zeros of $P$ are free, and
that a unique maximizing table forces $P$ to be nowhere zero, are proved here. -/
theorem walsh_moment_exposed_faces {n : ℕ} (F : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) :
    let P := fun x => ∑ S∈F,w S*cubeChi n S x
    let J := fun g : BoolCube n → ℝ => ∑ S∈F,w S*boolFourierCoeff n g S
    let ok := fun g : BoolCube n → ℝ => ∀ x, |g x| ≤ 1
    let M := 𝔼 x,|P x|
    IsGreatest {v | ∃ g, ok g ∧ J g=v} M ∧
      (∀ g, ok g → (J g=M ↔ ∀ x, (0<P x → g x=1) ∧ (P x<0 → g x= -1))) ∧
      ((∃! g, ok g ∧ J g=M) ↔ ∀ x,P x≠0) := by
  classical
  intro P J ok M
  have dot g : J g=𝔼 x,g x*P x := by
    dsimp only [J,P]; simp_rw [boolFourierCoeff_eq_expect,mul_sum,expect_sum_comm,mul_expect]
    apply sum_congr rfl; intro S _; apply expect_congr rfl; intro x _; ring
  have gap g : M-J g = (𝔼 x, (|P x| - g x*P x)) := by rw [dot,expect_sub_distrib]
  have nn g (hg : ok g) x : 0 ≤ |P x|-g x*P x := by
    have h := abs_le.mp (hg x); rcases le_total 0 (P x) with a|a
    · rw [abs_of_nonneg a]; nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) a]
    · rw [abs_of_nonpos a]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith only [h.1] : 0 ≤ 1+g x) a]
  have char g (hg : ok g) : J g=M ↔ ∀ x,(0<P x → g x=1) ∧ (P x<0 → g x= -1) := by
    have z : J g=M ↔ (∑ x, (|P x| - g x*P x))=0 := by
      have h := gap g; rw [expect_eq_sum_div_two_pow] at h
      constructor
      · intro e; rw [e,sub_self,eq_comm,div_eq_zero_iff] at h; exact h.resolve_right (by positivity)
      · intro e; rw [e,zero_div] at h; linarith
    rw [z,sum_eq_zero_iff_of_nonneg fun x _ => nn g hg x]
    constructor
    · intro h x; have e := h x (mem_univ _); constructor
      · intro hp; rw [abs_of_pos hp] at e
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp (show (g x-1)*P x=0 by linarith only [e])).resolve_right hp.ne')
      · intro hp; rw [abs_of_neg hp] at e
        have z := (mul_eq_zero.mp (show (g x+1)*P x=0 by linarith only [e])).resolve_right hp.ne
        linarith only [z]
    · intro h x _; rcases lt_trichotomy (P x) 0 with a|a|a
      · rw [abs_of_neg a,(h x).2 a]; ring
      · simp [a]
      · rw [abs_of_pos a,(h x).1 a]; ring
  let s := fun x => if P x<0 then (-1:ℝ) else 1
  have bound : ok s := by intro x; dsimp [s]; split_ifs <;> norm_num
  have att : J s=M := (char s bound).mpr
    (fun x => ⟨fun h => by simp [s,not_lt.mpr h.le],fun h => by simp [s,h]⟩)
  refine ⟨⟨⟨s,bound,att⟩,?_⟩,char,?_⟩
  · rintro v ⟨g,hg,rfl⟩; have h := gap g; rw [expect_eq_sum_div_two_pow] at h
    linarith only [h,div_nonneg (sum_nonneg (s := univ) fun x _ => nn g hg x)
      (by positivity : 0 ≤ (2:ℝ)^n)]
  · constructor
    · rintro ⟨g,_,uniq⟩ x bad
      let b := Function.update s x 0
      have hb : ok b := by intro y; by_cases e : y=x <;> simp [b,e,Function.update_of_ne,bound y]
      have bb : J b=M := (char b hb).mpr (fun y => by
        by_cases e : y=x
        · simp [e,bad]
        · simpa [b,Function.update_of_ne e] using (char s bound).mp att y)
      have impossible := congrFun ((uniq b ⟨hb,bb⟩).trans (uniq s ⟨bound,att⟩).symm) x
      simp [b,s,bad] at impossible
    · intro tie; refine ⟨s,⟨bound,att⟩,?_⟩; rintro g ⟨hg,hh⟩; funext x
      rcases lt_or_gt_of_ne (tie x) with a|a
      · simpa [s,a] using ((char g hg).mp hh x).2 a
      · simpa [s,not_lt.mpr a.le] using ((char g hg).mp hh x).1 a

end BooleanCube
