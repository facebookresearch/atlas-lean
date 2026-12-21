/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Optimal iid two-message codebooks with symbol-dependent detected erasures.**
Give each symbol $i$ of a finite alphabet a weight $s_i>0$, and let $S(q)$ be half the
expected total weight of the distinct symbols in two iid draws from a law $q$ on the
alphabet. Then $S(q)=\frac12\sum_i s_i(2q_i-q_i^2)$. If $t$ is such that
$q_i^*=\max(0,1-t/s_i)$ sums to one, then $q^*$ is the unique law maximizing $S$, and the gap
for any other law is half its $s$-weighted squared displacement from $q^*$ plus the linear
penalty $\sum_i q_i\max(0,t-s_i)$. When also $s_i\le1$ for every symbol, $S(q)$ can be read
as the expected decoding success for two equiprobable messages with iid codewords of law $q$,
where symbol $i$ survives with probability $s_i$ and an erasure counts as failure; the
theorem optimizes the sampling law, not a separately quantified decoder.

The cited passage is credited only for the iid sampling of the codewords; the erasure score
calculation, the optimum and the gap are derived here.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
(§18.2, proof of Theorem 18.5, p. 355)][polyanskiy2024itbook]. -/
public theorem erasure_codebook_waterfill {X : Type*} [Fintype X] [DecidableEq X]
    (s : X → ℝ) (hs : ∀ i, 0 < s i) (t : ℝ)
    (norm : (∑ i, max 0 (1 - t / s i)) = 1) :
    let u := fun i => max 0 (1-t/s i)
    let S := fun q : X → ℝ => ∑ a, ∑ b, q a*q b*(if a=b then s a else s a+s b)/2
    let law := fun q : X → ℝ => (∀ i, 0 ≤ q i) ∧ (∑ i,q i)=1
    IsGreatest {z | ∃ q, law q ∧ S q=z} (S u) ∧ ∀ q, law q →
      S q = (∑ i,s i*(2*q i-(q i)^2))/2 ∧
      S u-S q = (∑ i, s i*(q i-u i)^2)/2 + ∑ i, q i*max 0 (t-s i) ∧
      (S q=S u ↔ q=u) := by
  classical
  intro u S law
  have good : law u := ⟨fun i => le_max_left _ _,norm⟩
  have reduced (q : X → ℝ) (sum : ∑ i,q i=1) : S q = (∑ i,s i*(2*q i-(q i)^2))/2 := by
    have cell a b : q a*q b*(if a=b then s a else s a+s b)/2 =
        ((q a*s a)*q b + q a*(q b*s b) - if b=a then s a*(q a)^2 else 0)/2 := by
      by_cases h : a=b
      · subst b; simp; ring
      · simp [h,Ne.symm h]; ring
    dsimp only [S]; simp_rw [cell,←sum_div,sum_sub_distrib,sum_add_distrib];
    simp only [←mul_sum,sum,mul_one,sum_ite_eq',mem_univ,ite_true]
    rw [←sum_mul,sum,one_mul]; congr 1
    rw [←sum_add_distrib,←sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have slope i : s i*(1-u i) = t-max 0 (t-s i) := by
    by_cases h : s i ≤ t
    · have e : 1-t/s i ≤ 0 := by have := (one_le_div (hs i)).mpr h; linarith
      simp [u,max_eq_left e,max_eq_right (sub_nonneg.mpr h)]
    · have e : 0 ≤ 1-t/s i := by have := (div_le_one (hs i)).mpr (le_of_not_ge h); linarith
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]; dsimp only [u]
      rw [max_eq_right e]; field_simp [(hs i).ne']; ring
  have free i : u i * max 0 (t-s i) = 0 := by
    by_cases h : s i ≤ t
    · dsimp only [u]; have a := (one_le_div (hs i)).mpr h
      rw [max_eq_left (by linarith : 1-t/s i ≤ 0),zero_mul]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),mul_zero]
  have eq (q : X → ℝ) (hg : law q) : S u-S q = (∑ i,s i*(q i-u i)^2)/2 + ∑ i,q i*max 0 (t-s i) := by
    rw [reduced u norm,reduced q hg.2]; have pt i : s i*(2*u i-(u i)^2)-s i*(2*q i-(q i)^2) =
        s i*(q i-u i)^2 + 2*(q i*max 0 (t-s i)) + (2*t)*(u i-q i) := by
      linear_combination 2*(u i-q i)*slope i - 2*free i
    have z := sum_congr (rfl : (univ : Finset X)=univ) (fun i _ => pt i)
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
      norm,hg.2,sub_self,mul_zero,add_zero] at z; linarith only [z]
  have result (q : X → ℝ) (h : law q) : S q ≤ S u ∧ (S q=S u ↔ q=u) := by
    have nn i : 0 ≤ s i*(q i-u i)^2 := mul_nonneg (hs i).le (sq_nonneg _)
    have one := sum_nonneg (s:=univ) fun i _ => nn i
    have two := sum_nonneg (s:=univ) fun i _ => mul_nonneg (h.1 i) (le_max_left 0 (t-s i))
    refine ⟨by linarith only [eq q h,one,two],⟨?_,fun e => e ▸ rfl⟩⟩
    intro e; have z : ∑ i,s i*(q i-u i)^2 = 0 := by linarith only [eq q h,one,two,e]
    funext i; have a := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left (hs i).ne'))
  refine ⟨⟨⟨u,good,rfl⟩,?_⟩,fun q h => ⟨reduced q h.2,eq q h,(result q h).2⟩⟩
  rintro _ ⟨q,h,rfl⟩; exact (result q h).1

end InformationTheory
