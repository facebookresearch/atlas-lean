/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **Hellinger separation bounds the precision of a two-law estimator.**
For laws $p,q$ on a finite alphabet and a real statistic, let $m_p,m_q$ be its means,
$V_p,V_q$ its variances, and $h=\sum_x(\sqrt{p_x}-\sqrt{q_x})^2$. The squared mean shift
is at most $h[2(V_p+V_q)+(m_p-m_q)^2]$. In particular, for $h>0$ the average variance is
at least $(m_p-m_q)^2(1/h-1)/4$. For an unbiased estimator the shift is the difference of
the respective target values. Neither distribution needs to dominate the other.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.5(a), (VI.4), p. 661. The exercise asks for the
two-parameter variance bound for an unbiased estimator. The finite-law formulation for an
arbitrary statistic, with the difference of its actual means and the undivided inequality at
zero separation, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hellinger_variance_information {X : Type*} [Fintype X] (p q T : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    let m := fun (u : X → ℝ) => ∑ x, u x * T x
    let V := fun u => ∑ x, u x * (T x - m u) ^ 2
    let d := m p - m q
    let h := ∑ x, (√(p x) - √(q x)) ^ 2
    d ^ 2 ≤ h * (2 * (V p + V q) + d ^ 2) ∧
      (0 < h → d ^ 2 * (1 / h - 1) / 4 ≤ (V p + V q) / 2) := by
  intro m V d h
  let c := (m p+m q)/2
  let a := fun x => (T x-c)*(√(p x)+√(q x))
  let b := fun x => √(p x)-√(q x)
  have shift : ∑ x, a x*b x=d := by
    have e x : a x*b x=(p x*T x-p x*c)-(q x*T x-q x*c) := by
      dsimp [a,b]; rw [mul_assoc,← sq_sub_sq, sq_sqrt (hp _),sq_sqrt (hq _)]; ring
    simp_rw [e,sum_sub_distrib,← sum_mul,pn,qn,one_mul]; dsimp [d,m]; ring
  have centered (u : X → ℝ) (un : ∑ x, u x=1) : (∑ x, u x*(T x-c)^2)=V u+(m u-c)^2 := by
    have e x : u x*(T x-c)^2=u x*(T x-m u)^2+2*(m u-c)*(u x*T x)+u x*(c^2-(m u)^2) := by ring
    simp_rw [e,sum_add_distrib,← mul_sum,← sum_mul,un,one_mul]; change _ + _*m u+_= _; ring
  have bound : (∑ x, (a x)^2) ≤ 2*(V p+V q)+d^2 := by
    have term x : (a x)^2 ≤ 2*(p x*(T x-c)^2+q x*(T x-c)^2) := by
      have le : (√(p x)+√(q x))^2 ≤ 2*(p x+q x) := by
        nlinarith [sq_nonneg (√(p x)-√(q x)),sq_sqrt (hp x),sq_sqrt (hq x)]
      dsimp [a]; rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg (T x-c))]
    have le := sum_le_sum (s := univ) fun x _ => term x
    rw [← mul_sum,sum_add_distrib,centered p pn,centered q qn] at le
    dsimp only [c,d] at *
    linarith
  have cs := sum_mul_sq_le_sq_mul_sq univ a b
  rw [shift] at cs; have nn : 0≤h := sum_nonneg fun x _ => sq_nonneg _
  have main := cs.trans (mul_le_mul_of_nonneg_right bound nn); rw [mul_comm _ h] at main
  refine ⟨main,?_⟩; intro hh; apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  field_simp [hh.ne']; nlinarith

end InformationTheory
