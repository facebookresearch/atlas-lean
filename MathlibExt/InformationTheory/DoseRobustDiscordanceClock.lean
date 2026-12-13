/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **A randomized inspection cannot improve a balanced two-dose clock-disagreement test.**
Inspect two independent lifetimes at the same time and score a disagreement of their survival
bits. Parameterize time by the slow survival chance $x$. The fast regime has twice the rate,
so its survival chance is $x^2$. Apart from the common factor two, the rewards are $x(1-x)$
and $x^2(1-x^2)$, respectively. Choose $1/2<s$ with $2s^2<1$, and divide the fast reward
by $s(1+s)$. For any finite lottery of inspections with positive masses summing to one, the
smaller expected reward is at most $s(1-s)$. Equality requires every supported inspection
to have survival $s$. This compares arbitrary lotteries, not just fixed exposure times.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing between exponential rates.
Proved here: the unique support of optimal lotteries for the two scored disagreements.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dose_robust_discordance_clock {I : Type*} [Fintype I] (w x : I → ℝ)
    (wp : ∀ i, 0 < w i) (sum : ∑ i, w i = 1) (xi : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (s : ℝ) (lo : 1 / 2 < s) (hi : 2 * s ^ 2 < 1) :
    let A := fun z : ℝ => z*(1-z); let B := fun z : ℝ => z^2*(1-z^2)
    let D := s*(1+s); let V := min (∑ i,w i*A (x i)) ((∑ i,w i*B (x i))/D)
    V≤A s ∧ (V=A s ↔ ∀ i,x i=s) := by
  classical
  intro A B D V; have sp : 0<s := by linarith only [lo]
  have su : s<1 := by nlinarith only [hi,sq_nonneg (s-1)]
  have dp : 0<D := mul_pos sp (by linarith)
  let a := 2*s*(1-2*s^2); let b := 2*s-1
  have ap : 0<a := mul_pos (by positivity) (sub_pos.mpr hi)
  have bp : 0<b := by dsimp only [b]; linarith only [lo]
  have val : B s=D*A s := by dsimp only [A,B,D]; ring
  let f := fun z => a*A z+b*B z
  have gap z (zn : 0≤z) : f z≤f s ∧ (f z=f s → z=s) := by
    let K := b*z*(z+2*s)+(1-s)^2*(1+2*s)
    have kp : 0<K := add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (sq_pos_of_pos (sub_pos.mpr su)) (by positivity))
    have e : f s-f z=(z-s)^2*K := by dsimp only [f,A,B,K,a,b]; ring
    have n := mul_nonneg (sq_nonneg (z-s)) kp.le
    refine ⟨by linarith only [e,n],?_⟩; intro h; rw [h,sub_self] at e
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_right kp.ne'))
  let P := ∑ i,w i*A (x i); let Q := ∑ i,w i*B (x i)
  have avg : a*P+b*Q=∑ i,w i*f (x i) := by
    dsimp only [P,Q,f]; rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  have cap : a*P+b*Q≤f s := by
    rw [avg,←one_mul (f s),←sum, sum_mul]; apply sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (gap _ (xi i).1).1 (wp i).le
  have v₁ : V≤P := min_le_left _ _; have v₂ : V*D≤Q := (le_div_iff₀ dp).mp (min_le_right _ _)
  have get : V≤A s := by
    dsimp only [f] at cap; rw [val] at cap
    by_contra! h; nlinarith only [cap,mul_pos ap (sub_pos.mpr (h.trans_le v₁)),
      mul_pos bp (sub_pos.mpr ((mul_lt_mul_of_pos_right h dp).trans_le v₂))]
  refine ⟨get,?_⟩; constructor
  · intro e i; by_contra! ne
    have strict : a*P+b*Q<f s := by
      rw [avg,←one_mul (f s),←sum,sum_mul]; apply sum_lt_sum
        (fun j _ => mul_le_mul_of_nonneg_left (gap _ (xi j).1).1 (wp j).le)
      exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (gap _ (xi i).1).1
        (fun eq => ne ((gap _ (xi i).1).2 eq))) (wp i)⟩
    dsimp only [f] at strict; rw [val] at strict; rw [e] at v₁ v₂
    nlinarith only [strict,mul_le_mul_of_nonneg_left v₁ ap.le,mul_le_mul_of_nonneg_left v₂ bp.le]
  · intro all; dsimp only [V]; simp_rw [all]; rw [←sum_mul,←sum_mul,sum,one_mul,one_mul,val]
    field_simp; exact min_self _

end InformationTheory
