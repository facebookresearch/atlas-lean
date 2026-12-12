/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **Variance meets mean absolute deviation only at endpoints and the mean.**
For a finite probability law on $[-1,1]$ with mean $m$, the variance is at most the mean
of $|X-m|$. The gap is an average of nonnegative terms: $(X-m)(1-X)$ above the mean and
$(m-X)(1+X)$ below. It vanishes exactly when each positive-mass value belongs to
$\{-1,m,1\}$. For sign values both quantities also equal twice the independent-copy
disagreement probability and half the independent-copy mean squared difference.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, which asks for the relations linking variance,
independent-copy disagreement and mean absolute deviation for signs. The exact nonnegative
remainder for scores in [−1,1] and the three-value equality criterion are proved here, together
with the stated independent-copy identities for signs. -/
theorem variance_absolute_deviation_rigidity {I : Type*} [Fintype I] (p x : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    let m := ∑ i, p i*x i
    let V := ∑ i, p i*(x i-m)^2
    let A := ∑ i, p i*|x i-m|
    let d := fun i => if m ≤ x i then (x i-m)*(1-x i) else (m-x i)*(1+x i)
    A - V = ∑ i, p i*d i ∧ V ≤ A ∧
      (A = V ↔ ∀ i, 0 < p i → x i = -1 ∨ x i = m ∨ x i = 1) ∧
      ((∀ i, x i = 1 ∨ x i = -1) →
        V = 2 * ∑ i, ∑ j, if x i = x j then 0 else p i*p j) ∧
      V = (∑ i, p i * ∑ j, p j*(x i-x j)^2) / 2 := by
  classical
  intro m V A d
  let h i := x i - m
  have center : (∑ i, p i*h i) = 0 := by
    dsimp [h]; simp_rw [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul]; exact sub_self _
  have lin i : |x i-m|-(x i-m)^2 = d i + m*h i := by
    dsimp only [d,h]; split_ifs with le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge le))]; ring
  have eq : A-V = ∑ i,p i*d i := by
    dsimp only [A,V]; simp_rw [← sum_sub_distrib,← mul_sub,lin,mul_add,sum_add_distrib]
    have term i : p i*(m*h i) = m*(p i*h i) := by ring
    simp_rw [term,← mul_sum,center,mul_zero,add_zero]
  have lo : -1 ≤ m := by
    calc -1 = ∑ i,p i*(-1) := by rw [← sum_mul,mass]; ring
         _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).1 (hp j)
  have hi : m ≤ 1 := by
    calc _ ≤ ∑ i,p i*1 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).2 (hp j)
         _ = _ := by simpa using mass
  have per i : 0 ≤ d i ∧ (d i=0 ↔ x i = -1 ∨ x i=m ∨ x i=1) := by
    dsimp only [d]; split_ifs with le
    · refine ⟨mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (hx i).2), ?_⟩
      rw [mul_eq_zero,sub_eq_zero,sub_eq_zero]; grind
    · refine ⟨mul_nonneg (by linarith) (by linarith [(hx i).1]), ?_⟩
      rw [mul_eq_zero]; constructor
      · rintro (h|h)
        · right; left; linarith
        · left; linarith
      · rintro (h|h|h)
        · right; linarith
        · left; linarith
        · exfalso; linarith only [le,h,hi]
  have nn i := mul_nonneg (hp i) (per i).1
  have double : (∑ i, p i * ∑ j, p j*(x i-x j)^2) = 2*V := by
    have row i : (∑ j, p j*(x i-x j)^2) = h i ^ 2 + V := by
      have t j : p j*(x i-x j)^2 = p j*(h i)^2 - 2*h i*(p j*h j) + p j*(h j)^2 := by dsimp [h]; ring
      simp_rw [t,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,mass,center,
        mul_zero,sub_zero,one_mul]; rfl
    simp_rw [row,mul_add,sum_add_distrib,← sum_mul,mass,one_mul]; change V+V=2*V; ring
  refine ⟨eq,sub_nonneg.mp (eq ▸ sum_nonneg fun i _ => nn i),?_,?_,by linarith⟩
  · rw [← sub_eq_zero,eq,sum_eq_zero_iff_of_nonneg fun i _ => nn i]; constructor
    · intro z i pos; exact (per i).2.mp ((mul_eq_zero.mp (z i (mem_univ i))).resolve_left pos.ne')
    · intro z i _; rcases (hp i).eq_or_lt with zero|pos
      · rw [← zero,zero_mul]
      · rw [(per i).2.mpr (z i pos),mul_zero]
  · intro sign
    have t i j : p i*(p j*(x i-x j)^2) = 4*(if x i=x j then 0 else p i*p j) := by
      rcases sign i with hi|hi <;> rcases sign j with hj|hj <;> rw [hi,hj] <;> norm_num <;> ring
    simp_rw [mul_sum,t,← mul_sum] at double; linarith

end MathlibExt.Probability
