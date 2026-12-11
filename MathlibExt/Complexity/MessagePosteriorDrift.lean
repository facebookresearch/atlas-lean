/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.Pinsker
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Real MathlibExt.InformationTheory.Pinsker

private def marginal {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : (Fin n → A) → ℝ) (i : Fin n) (a : A) := ∑ x with x i=a,q x
private lemma marginal_sum {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : (Fin n → A) → ℝ) (i : Fin n) (F : A → ℝ) :
    (∑ a,marginal q i a*F a) = ∑ x,q x*F (x i) := by
  unfold marginal; simp_rw [sum_mul,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro x _; simp

/-- **A message cannot appreciably bias many independent coordinates.**
Suppose $n$ independent coordinates have respective probability masses $p_i$ on one
finite alphabet. A message takes values in a finite set with probabilities
$m_b$. For each positive-probability message let $q_b$ be the conditional law of the
whole word, so mixing these laws gives the original product law. Let $D_{bi}$ be total
variation (half the sum of absolute differences) between coordinate $i$'s posterior and
its original law. Then $2\sum_i D_{bi}^2\le-\log m_b$ whenever $m_b>0$, and
$2\sum_b m_b\sum_i D_{bi}^2\le-\sum_b m_b\log m_b$. Logs are natural and zero-mass
messages contribute zero.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Corollary 6.8, p. 81, with Fact 6.4, p. 79.
The squared-distance and per-message forms imply the source's mean-distance bound. -/
theorem message_posterior_drift {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (n : ℕ) (p : Fin n → A → ℝ) (p0 : ∀ i a, 0 ≤ p i a)
    (p1 : ∀ i, ∑ a, p i a = 1) (m : B → ℝ) (m0 : ∀ b, 0 ≤ m b)
    (q : B → (Fin n → A) → ℝ) (q0 : ∀ b x, 0 ≤ q b x)
    (q1 : ∀ b, 0 < m b → ∑ x, q b x = 1)
    (mix : ∀ x, (∑ b, m b * q b x) = ∏ i, p i (x i)) :
    let D := fun b i => (∑ a, |(∑ x with x i=a,q b x)-p i a|)/2
    (∀ b, 0<m b → 2*∑ i,D b i^2 ≤ -log (m b)) ∧
      2*(∑ b,m b*∑ i,D b i^2) ≤ -(∑ b,m b*log (m b)) := by
  classical
  intro D
  have point b (pos : 0<m b) : 2*∑ i,D b i^2 ≤ -log (m b) := by
    let u := marginal (q b); let P (x : Fin n → A) := ∏ i,p i (x i)
    let Q (x : Fin n → A) := ∏ i,u i (x i)
    have u0 i a : 0≤u i a := sum_nonneg fun x _ => q0 b x
    have u1 i : ∑ a,u i a=1 := by
      simpa [u] using (marginal_sum (q b) i (fun _ => 1)).trans (by simpa using q1 b pos)
    have cap x : m b*q b x≤P x :=
      (single_le_sum (fun t _ => mul_nonneg (m0 t) (q0 t x)) (mem_univ b)).trans_eq (mix x)
    have pp x (h : 0<q b x) i : 0<p i (x i) := lt_of_le_of_ne (p0 ..) (fun z => by
      have emp : P x=0 := prod_eq_zero (mem_univ i) z.symm
      have := cap x; nlinarith [mul_pos pos h])
    have up x (i : Fin n) : q b x ≤ u i (x i) := single_le_sum (fun j _ => q0 b j) (by simp)
    have ac i a (h : p i a=0) : u i a=0 := by
      apply sum_eq_zero; intro x hx
      have eq := (mem_filter.mp hx).2; by_contra! bad
      have := pp x (lt_of_le_of_ne (q0 b x) (Ne.symm bad)) i; simp [eq,h] at this
    have pk i := csiszar_kullback_pinsker_of_support (u i) (p i) (u0 i) (p0 i) (u1 i) (p1 i) (ac i)
    have qmass : ∑ x,Q x=1 := by simp [Q, ← Fintype.prod_sum,u1]
    have lift i : (∑ a,u i a*log (u i a/p i a)) = ∑ x,q b x*log (u i (x i)/p i (x i)) :=
      marginal_sum ..
    have logs x : q b x*(∑ i,log (u i (x i)/p i (x i)))=q b x*log (Q x/P x) := by
      rcases (q0 b x).eq_or_lt with z|gt
      · simp [← z]
      · congr 1; rw [show Q x/P x=∏ i,u i (x i)/p i (x i) by simp [Q,P,prod_div_distrib],
          log_prod (fun i _ => (div_pos (gt.trans_le (up x i)) (pp x gt i)).ne')]
    have bound x : q b x*log (Q x/P x) ≤ Q x-q b x-q b x*log (m b) := by
      rcases (q0 b x).eq_or_lt with z|gt
      · simp [← z,Q,prod_nonneg fun i _ => u0 i (x i)]
      · have qp : 0<Q x := prod_pos fun i _ => gt.trans_le (up x i)
        have prior : 0<P x := (mul_pos pos gt).trans_le (cap x)
        have id : log (Q x/P x)=log (Q x/q b x)+log (q b x/P x) := by
          simp only [log_div qp.ne' prior.ne',log_div qp.ne' gt.ne',log_div gt.ne' prior.ne']; ring
        have upper := log_le_sub_one_of_pos (div_pos qp gt)
        have lower : log (q b x/P x) ≤ -log (m b) := by
          rw [← log_inv]; apply log_le_log (div_pos gt prior)
          rw [div_le_iff₀ prior,inv_mul_eq_div,le_div_iff₀ pos]; linarith [cap x]
        rw [id]; have H := mul_le_mul_of_nonneg_left (add_le_add upper lower) gt.le
        convert H using 1; field_simp; ring
    calc 2*∑ i,D b i^2 ≤ ∑ i,∑ a,u i a*log (u i a/p i a) := by
           rw [mul_sum]; apply sum_le_sum; intro i _; dsimp only [D]
           change 2*((∑ a,|u i a-p i a|)/2)^2 ≤ _; nlinarith [pk i]
         _ = ∑ x,q b x*log (Q x/P x) := by simp_rw [lift]; rw [sum_comm]; simp_rw [← mul_sum,logs]
         _ ≤ _ := (sum_le_sum (s := univ) fun x _ => bound x).trans_eq (by
           rw [sum_sub_distrib,sum_sub_distrib, ← sum_mul,qmass,q1 b pos]; ring)
  refine ⟨point,?_⟩; rw [mul_sum, ← sum_neg_distrib]; apply sum_le_sum; intro b _
  rcases (m0 b).eq_or_lt with z|gt
  · simp [← z]
  · nlinarith only [mul_le_mul_of_nonneg_left (point b gt) gt.le]

end MathlibExt.Computability.CommunicationComplexity
