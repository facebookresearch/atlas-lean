/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset Filter Set Topology

private lemma hinge_slopes (a b t : ℝ) (hb : 0 < b) :
    HasDerivWithinAt (fun s => min a (s*b)) (if t < a/b then b else 0) (Set.Ici t) t ∧
    HasDerivWithinAt (fun s => min a (s*b)) (if t ≤ a/b then b else 0) (Set.Iic t) t := by
  have line : HasDerivAt (fun s : ℝ => s*b) b t := by simpa using (hasDerivAt_id' t).mul_const b
  constructor
  · by_cases h : t < a/b
    · rw [ite_eq_left h];apply line.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
      exact min_eq_right ((lt_div_iff₀ hb).mp hs).le
    · rw [ite_eq_right h]
      apply (hasDerivAt_const t a).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact min_eq_left ((div_le_iff₀ hb).mp ((le_of_not_gt h).trans hs))
  · by_cases h : t ≤ a/b
    · rw [ite_eq_left h];apply line.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact min_eq_right ((le_div_iff₀ hb).mp (hs.trans h))
    · rw [ite_eq_right h]
      apply (hasDerivAt_const t a).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))] with s hs
      exact min_eq_left ((div_lt_iff₀ hb).mp hs).le

/-- **The slope jumps of the optimal testing risk recover the likelihood-ratio masses.**
Let $X$ be a finite type, possibly empty, let $p:X\to\mathbb R$ be arbitrary and
$q:X\to\mathbb R$ positive at every point; neither needs to sum to one. Write
$L_x=p_x/q_x$ and $B(s)=\sum_x\min(p_x,sq_x)$ for $s\in\mathbb R$. For every real $t$:
the minimum of $\sum_x\bigl(p_x(1-f_x)+tq_xf_x\bigr)$ over all $f:X\to\mathbb R$ with
$0\le f_x\le1$ for every $x$ exists and equals $B(t)$; the right derivative of $B$ at $t$
(within $[t,\infty)$) is $\sum_{x:\,L_x>t}q_x$; the left derivative (within
$(-\infty,t]$) is $\sum_{x:\,L_x\ge t}q_x$; their difference is $\sum_{x:\,L_x=t}q_x$;
and $t$ times this difference is $\sum_{x:\,L_x=t}p_x$.

In the probability case, $p$ and $q$ are laws on $X$, $t\ge0$ weighs an error under $q$
against an error under $p$, and $f_x$ is the chance that a randomized test choosing between
the two hypotheses picks $p$ on observing $x$; then $B(t)$ is the least weighted risk. The
slope drops of $B$ give the law of the likelihood ratio $L$ under $q$, and $t$ times them
its law under $p$; this recovers the distributions of the ratio, not the laws $p$ and $q$ on
$X$ themselves. At $t=0$ the left derivative is taken for the formula of $B$ on all of
$\mathbb R$; a negative weight has no meaning in this interpretation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.4, proof preceding Theorem 14.11, p. 284, computes the support value
of a weighted likelihood-ratio test. The one-sided derivatives and recovery of both discrete
ratio laws from the entire optimal cost curve are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem testing_envelope_likelihood_law {X : Type*} [Fintype X] (p q : X → ℝ)
    (hq : ∀ x, 0 < q x) (t : ℝ) :
    let L := fun x => p x / q x
    let B := fun s : ℝ => ∑ x, min (p x) (s*q x)
    let risk := fun f : X → ℝ => ∑ x, (p x*(1-f x) + t*q x*f x)
    let right := derivWithin B (Set.Ici t) t
    let left := derivWithin B (Set.Iic t) t
    IsLeast {z | ∃ f : X → ℝ, (∀ x, f x ∈ Set.Icc 0 1) ∧ risk f=z} (B t) ∧
      right = (∑ x, if t<L x then q x else 0) ∧
      left = (∑ x, if t≤L x then q x else 0) ∧
      left-right = (∑ x, if L x=t then q x else 0) ∧
      t*(left-right) = ∑ x, if L x=t then p x else 0 := by
  classical
  intro L B risk right left
  have r : right=∑ x,if t<L x then q x else 0 :=
    (HasDerivWithinAt.fun_sum (s := Set.Ici t) (fun x (_ : x ∈ Finset.univ) =>
      (hinge_slopes (p x) (q x) t (hq x)).1)).derivWithin (uniqueDiffWithinAt_Ici t)
  have l : left=∑ x,if t≤L x then q x else 0 :=
    (HasDerivWithinAt.fun_sum (s := Set.Iic t) (fun x (_ : x ∈ Finset.univ) =>
      (hinge_slopes (p x) (q x) t (hq x)).2)).derivWithin (uniqueDiffWithinAt_Iic t)
  have jump : left-right=∑ x,if L x=t then q x else 0 := by
    rw [r,l,←sum_sub_distrib];apply sum_congr rfl;intro x _
    split_ifs <;> grind
  refine ⟨⟨?_,?_⟩,r,l,jump,?_⟩
  · let f := fun x => if p x ≤ t*q x then (0:ℝ) else 1
    refine ⟨f,fun x => by dsimp only [f];split_ifs <;> norm_num,?_⟩
    apply sum_congr rfl;intro x _;by_cases h : p x ≤ t*q x
    · simp [f,h]
    · simp [f,h,min_eq_right (le_of_not_ge h)]
  · rintro _ ⟨f,hf,rfl⟩;apply sum_le_sum;intro x _
    have h := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left (p x) (t*q x)) (sub_nonneg.mpr (hf x).2))
      (mul_le_mul_of_nonneg_right (min_le_right (p x) (t*q x)) (hf x).1)
    linarith only [h]
  · rw [jump,mul_sum];apply sum_congr rfl;intro x _;by_cases e : L x=t
    · simp only [ite_eq_left e];exact ((div_eq_iff (hq x).ne').mp e).symm
    · simp [e]

end InformationTheory
