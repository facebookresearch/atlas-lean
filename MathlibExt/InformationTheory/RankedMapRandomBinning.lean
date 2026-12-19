/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset

private noncomputable def firstBin {n m : ℕ} (hn : 0 < n) (c : Fin n → Fin m) (b : Fin m) : Fin n :=
  let S := univ.filter (fun j => c j = b)
  if h : S.Nonempty then S.min' h else ⟨0,hn⟩

private lemma first_is {n m : ℕ} (hn : 0 < n) (c : Fin n → Fin m) (i : Fin n) :
    firstBin hn c (c i)=i ↔ ∀ j < i, c j ≠ c i := by
  classical
  let S := univ.filter (fun j => c j = c i)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  let hS : S.Nonempty := ⟨i,hi⟩
  have e : firstBin hn c (c i)=S.min' hS := dite_eq_left hS
  rw [e];constructor
  · intro eq j lt clash;have h := S.min'_le j (mem_filter.mpr ⟨mem_univ _,clash⟩);omega
  · intro no;apply le_antisymm (S.min'_le i hi);by_contra! lt
    exact no _ lt (mem_filter.mp (S.min'_mem hS)).2

private lemma avoid_prob {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    (∑ c : Fin n → Fin m, (if ∀ j < i, c j ≠ c i then (1:ℝ) else 0)) / (m:ℝ)^n =
      (1-1/(m:ℝ))^i.val := by
  classical
  let v : ℝ := 1/(m:ℝ)
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmv : (m:ℝ)*v=1 := by dsimp only [v];field_simp
  let mask (b : Fin m) (j : Fin n) (a : Fin m) : ℝ :=
    if j=i then (if a=b then v else 0) else if j<i ∧ a=b then 0 else v
  have atom (b : Fin m) (c : Fin n → Fin m) :
      (∏ j, mask b j (c j)) = if c i=b ∧ ∀ j<i,c j≠b then v^n else 0 := by
    by_cases h : c i=b ∧ ∀ j<i,c j≠b
    · rw [ite_eq_left h];have eq j : mask b j (c j)=v := by
        by_cases hj : j=i
        · subst j;simp [mask,h.1]
        · have na : ¬(j<i ∧ c j=b) := fun a => h.2 j a.1 a.2
          simp [mask,hj,na]
      simp [eq]
    · rw [ite_eq_right h];by_cases e : c i=b
      · obtain ⟨j,hj,ej⟩ : ∃ j<i,c j=b := by simpa using Classical.not_forall.mp (fun H => h ⟨e,H⟩)
        exact prod_eq_zero (mem_univ j) (by simp [mask,hj.ne,hj,ej])
      · exact prod_eq_zero (mem_univ i) (by simp [mask,e])
  have loc (b : Fin m) (j : Fin n) : (∑ a,mask b j a) =
      if j=i then v else if j<i then 1-v else 1 := by
    by_cases e : j=i
    · subst j;simp [mask]
    · by_cases h : j<i
      · have diff a : mask b j a = v-(if a=b then v else 0) := by
          by_cases t : a=b <;> simp [mask,e,h,t]
        simp [diff,sum_sub_distrib,e,h,nsmul_eq_mul,hmv]
      · simp [mask,e,h,nsmul_eq_mul,hmv]
  have prod (b : Fin m) : (∑ c : Fin n → Fin m, ∏ j,mask b j (c j)) = v*(1-v)^i.val := by
    rw [←Fintype.prod_sum];simp_rw [loc]
    have eq (j : Fin n) : (if j=i then v else if j<i then 1-v else 1) =
        (if j=i then v else 1)*(if j<i then 1-v else 1) := by by_cases h : j=i <;> simp [h]
    simp_rw [eq];rw [prod_mul_distrib,Fintype.prod_ite_eq',←Finset.prod_filter]
    have seteq : (univ.filter fun j : Fin n => j<i) = Iio i := by ext;simp
    simp [seteq,Fin.card_Iio]
  have unique (c : Fin n → Fin m) : (∑ b,∏ j,mask b j (c j)) =
      (if ∀ j<i,c j≠c i then (1:ℝ) else 0)*v^n := by
    simp_rw [atom];rw [sum_eq_single (c i)];swap;· intro b _ ne;simp [Ne.symm ne]
    · by_cases e : ∀ j<i,c j≠c i <;> simp [e]
    · simp
  have lhs : (∑ c : Fin n → Fin m, ∑ b, ∏ j,mask b j (c j)) = (1-v)^i.val := by
    rw [sum_comm]
    simp only [prod,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,hmv,one_mul]
  simp_rw [unique] at lhs;rw [←sum_mul] at lhs
  simpa only [v,one_div,div_eq_mul_inv,one_mul,inv_pow] using lhs

/-- **The mean MAP success of a uniform random binning is an exact geometric rank sum.**
Let $n>0$ and $m>0$, and let $p_0\ge p_1\ge\dots\ge p_{n-1}$ be real weights on the
ranks $0,\dots,n-1$, nonincreasing in the rank and otherwise arbitrary. A binning assigns a
bin among $m$ bins to every rank; all $m^n$ binnings are averaged with equal weight. There is
a decoder, a function of the binning and the received bin, with three properties. For every
binning and every rank $i$, given the bin of $i$ it returns a rank in that bin whose weight
is at least $p_i$. For a fixed input rank $i$, the fraction of binnings in which it returns
$i$ is $(1-1/m)^i$; this holds for every rank, whatever its weight. Averaged over binnings,
the sum of the weights $p_i$ of the correctly decoded ranks equals the weighted average
$\sum_i p_i(1-1/m)^i$.

When the weights are nonnegative and sum to one, and the source symbol is drawn from them
independently of a uniformly random binning, such a decoder is a MAP decoder and this
weighted average is its success probability.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.1, proof of Theorem 11.5, pp. 215–216, identifies the MAP decoder
within a bin and then bounds a different threshold decoder. The exact finite-alphabet mean
for rank-tiebroken MAP decoding is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ranked_map_random_binning {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (p : Fin n → ℝ) (hp : Antitone p) :
    ∃ g : (Fin n → Fin m) → Fin m → Fin n,
      (∀ c i, c (g c (c i)) = c i ∧ p i ≤ p (g c (c i))) ∧
      (∀ i, (∑ c : Fin n → Fin m, if g c (c i)=i then (1:ℝ) else 0)/(m:ℝ)^n =
        (1-1/(m:ℝ))^i.val) ∧
      (∑ c : Fin n → Fin m, ∑ i, if g c (c i)=i then p i else 0)/(m:ℝ)^n =
        ∑ i,p i*(1-1/(m:ℝ))^i.val := by
  classical
  let g := @firstBin n m hn
  have he (c : Fin n → Fin m) (i : Fin n) := first_is hn c i
  have one (i : Fin n) : (∑ c : Fin n → Fin m,if g c (c i)=i then (1:ℝ) else 0)/(m:ℝ)^n =
      (1-1/(m:ℝ))^i.val := by simpa only [g,he] using avoid_prob hm i
  refine ⟨g,?_,one,?_⟩
  · intro c i;let S := univ.filter (fun j => c j=c i)
    have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hs : firstBin hn c (c i) = S.min' ⟨i,hi⟩ := dite_eq_left ⟨i,hi⟩
    change c (firstBin hn c (c i)) = c i ∧ p i ≤ p (firstBin hn c (c i))
    rw [hs];exact ⟨(mem_filter.mp (S.min'_mem _)).2,hp (S.min'_le i hi)⟩
  · rw [sum_comm,sum_div];apply sum_congr rfl;intro i _;rw [←one i]
    rw [mul_div_assoc',mul_sum];congr 1;apply sum_congr rfl;intro c _;split_ifs <;> simp

end InformationTheory
