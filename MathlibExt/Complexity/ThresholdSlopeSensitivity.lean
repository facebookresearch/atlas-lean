/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma diag {n} (p f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (sep : ∀ x, 0 < f x * p x) (i : Fin n) (d : BoolCube n → ℝ)
    (sd : ∀ x, d x = 1 ∨ d x = -1) (same : ∀ x, d (flipCoord x i) = d x)
    (aligned : ∀ x, 0 ≤ d x * cubeVal (x i) * (p x - p (flipCoord x i))) :
    boolInfluence f i = 𝔼 x,f x*(cubeVal (x i)*d x) := by
  let v x := f x*(cubeVal (x i)*d x)
  have step x : ((f x-f (flipCoord x i))/2)^2 = (v x+v (flipCoord x i))/2 := by
    have c := aligned x; have h := sep x; have h' := sep (flipCoord x i)
    rcases sg x with a|a <;> rcases sg (flipCoord x i) with b|b <;> rcases sd x with s|s <;>
      cases e : x i <;> norm_num [v,a,b,s,same,e] at c h h' ⊢ <;> linarith
  change (𝔼 x, ((f x-f (flipCoord x i))/2)^2) = 𝔼 x,v x
  simp_rw [step, ← expect_div,expect_add_distrib,expect_comp_flipCoord]; ring

private lemma off {n} (d : Fin n → BoolCube n → ℝ) (sg : ∀ i x, d i x = 1 ∨ d i x = -1)
    (free : ∀ i x, d i (flipCoord x i) = d i x) {i j : Fin n} (ne : i ≠ j) :
    (𝔼 x, (cubeVal (x i)*d i x)*(cubeVal (x j)*d j x)) ≤ boolInfluence (d i) j := by
  let v x := (cubeVal (x i)*d i x)*(cubeVal (x j)*d j x)
  have bound x : (v x+v (flipCoord x j))/2 ≤ if d i (flipCoord x j) ≠ d i x then (1:ℝ) else 0 := by
    rcases sg i x with a|a <;> rcases sg i (flipCoord x j) with b|b <;>
      rcases sg j x with c|c <;> cases e : x i <;> cases t : x j <;>
      norm_num [v,free,ne,e,t,a,b,c]
  have h := expect_le_expect (s := univ) fun x _ => bound x
  rw [← expect_div,expect_add_distrib,expect_comp_flipCoord] at h
  rw [boolInfluence_eq_expect_ite_ne (sg i)]; change (𝔼 x,v x) ≤ _; linarith

/-- **The slope signs bound the sensitivity of a threshold decision.**
Let a real score $p$ on $n$ uniform signs strictly represent a sign-valued decision $f$:
$f(x)p(x)>0$ everywhere. For each position $i$ take a sign-valued table $d_i$ independent
of bit $i$, agreeing with the sign of the slope of $p$ along that bit whenever the slope
is nonzero. Then the square of the total influence of $f$ is at most $n$ plus the sum of
the total influences of the $d_i$. Here influence counts expected changes under single
bit flips, and the slope is half the positive-end minus negative-end score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.45(a–d), p. 139, asks for slope-sign influence estimates in a
degree induction for polynomial threshold functions. Theorem 5.37, p. 134, gives an asymptotic
sensitivity result. The finite recurrence for a supplied score with arbitrary admissible signs
at zero slope is proved here. -/
theorem threshold_slope_sensitivity {n : ℕ} (p f : BoolCube n → ℝ) (d : Fin n → BoolCube n → ℝ)
    (sg : ∀ x, f x = 1 ∨ f x = -1) (sep : ∀ x, 0 < f x * p x)
    (sd : ∀ i x, d i x = 1 ∨ d i x = -1) (free : ∀ i x, d i (flipCoord x i) = d i x)
    (aligned : ∀ i x, 0 ≤ d i x * cubeVal (x i) * (p x - p (flipCoord x i))) :
    boolTotalInfluence f^2 ≤ n + ∑ i,boolTotalInfluence (d i) := by
  let v i (x : BoolCube n) := cubeVal (x i)*d i x
  have I : boolTotalInfluence f = 𝔼 x,f x*(∑ i,v i x) := by
    simp only [boolTotalInfluence,mul_sum,expect_sum_comm]; exact sum_congr rfl fun i _ =>
      diag p f sg sep i (d i) (sd i) (free i) (aligned i)
  have cs := expect_mul_sq_le_sq_mul_sq univ f (fun x => ∑ i,v i x)
  have one x : f x^2=1 := by rcases sg x with h|h <;> simp [h]
  simp only [← I,one,Fintype.expect_const,one_mul] at cs
  have b i j : (𝔼 x,v i x*v j x) ≤ (if i=j then 1 else 0) + boolInfluence (d i) j := by
    by_cases e : i=j
    · subst j; have vs x : v i x*v i x=1 := by
        rcases sd i x with a|a <;> cases h : x i <;> norm_num [v,a,h]
      simp [vs,boolInfluence_nonneg]
    · simpa [e,v] using off d sd free e
  have D x : (∑ i,v i x)^2 = ∑ i,∑ j,v i x*v j x := by rw [sq,sum_mul]; simp_rw [mul_sum]
  simp_rw [D,expect_sum_comm] at cs
  refine cs.trans ((sum_le_sum fun i _ => sum_le_sum fun j _ => b i j).trans_eq ?_)
  simp [sum_add_distrib,boolTotalInfluence]

end BooleanCube
