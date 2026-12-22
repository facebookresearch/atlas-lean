/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma telescope (F : ℕ → ℝ) (n : ℕ) :
    (∑ j∈range n,(F (j+1)-F j))=F n-F 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; ring

/-- **Exact total variation distance to a one-sided stochastic-order constraint.**
On a chain with $n+1$ atoms, write $F(k)$ and $G(k)$ for the mass on the first $k$
atoms of two probability laws. To make the first law stochastically at least as large
as the second, its cumulative masses must be at most $G(k)$. The least variation cost
is the largest prefix excess $F(k)-G(k)$, including the empty prefix. An attaining
law has cumulative masses $\max(F(k)-e,0)$ before the last atom and total mass one,
where $e$ is that largest excess. Thus the cost is zero precisely in the already
ordered case. Total variation uses half the sum of absolute differences of atom masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about total variation between finite
laws. The exact least repair cost subject to ordered cumulative probabilities is proved here. -/
theorem stochastic_order_variation_repair (n : ℕ) (F G : ℕ → ℝ) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (f1 : F (n + 1) = 1) (g1 : G (n + 1) = 1) (fm : Monotone F) (gm : Monotone G) :
    let a := fun (u : ℕ → ℝ) j => u (j+1)-u j
    let TV := fun u => (∑ j∈range (n+1),|a F j-a u j|)/2
    let valid := fun u : ℕ → ℝ => u 0=0 ∧ u (n+1)=1 ∧ Monotone u ∧ ∀ j≤n+1,u j≤G j
    let e := (range (n+1)).sup' (by simp) (fun j => F j-G j)
    let Q := fun j => if j≤n then max (F j-e) 0 else 1
    valid Q ∧ TV Q=e ∧ IsLeast {t | ∃ u,valid u ∧ TV u=t} e ∧
      (e=0 ↔ ∀ j≤n+1,F j≤G j) := by
  classical
  intro a TV valid e Q
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_sup' (s := range (n+1)) (by simp) (fun j => F j-G j)
  change e=F j-G j at ej; have jn := Nat.le_of_lt_succ (mem_range.mp hj)
  have lb t (ht : t≤n) : F t-G t≤e :=
    le_sup' (fun j => F j-G j) (mem_range.mpr (Nat.lt_succ_of_le ht))
  have ge : 0≤e := by have z := lb 0 (Nat.zero_le _); rwa [f0,g0,sub_zero] at z
  have gf k : 0≤G k := g0 ▸ gm (Nat.zero_le k)
  have fe : e≤F n := by rw [ej]; linarith only [gf j,fm jn]
  have atom k (hk : k<n) : a Q k≤a F k := by
    dsimp only [a,Q]; rw [ite_eq_left (show k+1≤n from hk),ite_eq_left hk.le]
    have m := fm (Nat.le_succ k); rcases le_total e (F k) with le|le
    · rw [max_eq_left (sub_nonneg.mpr (le.trans m)),max_eq_left (sub_nonneg.mpr le)]; linarith
    · rw [max_eq_right (sub_nonpos.mpr le)]; rcases le_total e (F (k+1)) with h|h
      · rw [max_eq_left (sub_nonneg.mpr h)]; linarith
      · rw [max_eq_right (sub_nonpos.mpr h)]; linarith
  have zero : Q 0=0 := by simp [Q,f0,ge]
  have one : Q (n+1)=1 := by simp [Q]
  have last : Q n=F n-e := by simp [Q,sub_nonneg.mpr fe]
  have feasible : valid Q := by
    refine ⟨zero,one,?_,?_⟩
    · intro i k ik; dsimp only [Q]; split_ifs with m h
      · exact max_le_max_right 0 (sub_le_sub_right (fm ik) _)
      · apply max_le _ zero_le_one; linarith only [fm (show i≤n+1 by omega),f1,ge]
      · omega
      · rfl
    · intro k hk; rcases le_or_gt k n with kn|nk
      · rw [show Q k=max (F k-e) 0 from ite_eq_left kn]
        exact max_le (by linarith only [lb k kn]) (gf _)
      · obtain rfl : k=n+1 := by omega
        rw [one,g1]
  have sums u k : (∑ i∈range k,(a F i-a u i))=F k-F 0-(u k-u 0) := by
    dsimp only [a]; rw [sum_sub_distrib,telescope,telescope]
  have attained : TV Q=e := by
    dsimp only [TV]; rw [sum_range_succ,sum_congr rfl (fun i hi => abs_of_nonneg (sub_nonneg.mpr
      (atom i (mem_range.mp hi)))),sums,f0,zero,last]
    have hh : a F n-a Q n= -e := by dsimp only [a]; rw [f1,one,last]; ring
    rw [hh,abs_neg,abs_of_nonneg ge]; ring
  have bound u (hu : valid u) : e≤TV u := by
    let b := fun i => a F i-a u i
    have total : (∑ i∈range (n+1),b i)=0 := by rw [sums,f0,f1,hu.1,hu.2.1]; ring
    have tvp : 2*TV u=∑ i∈range (n+1),(|b i|+b i) := by
      rw [sum_add_distrib,total,add_zero]; dsimp only [TV,b]; ring
    have bound : 2*∑ i∈range j,b i ≤ ∑ i∈range (n+1),(|b i|+b i) := by
      rw [mul_sum]; have each i : 2*b i≤|b i|+b i := by linarith only [le_abs_self (b i)]
      apply (sum_le_sum (fun i _ => each i)).trans
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i _ _; linarith only [neg_abs_le (b i)]
    have s : (∑ i∈range j,b i)=F j-u j := by rw [sums,f0,hu.1]; ring
    rw [s,←tvp] at bound; linarith only [bound,ej,hu.2.2.2 j (by omega)]
  refine ⟨feasible,attained,⟨⟨Q,feasible,attained⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨u,hu,rfl⟩; exact bound _ hu
  · intro z k hk; rcases le_or_gt k n with kn|nk
    · linarith only [lb k kn,z]
    · obtain rfl : k=n+1 := by omega
      rw [f1,g1]
  · intro ordered; exact le_antisymm (by linarith only [ej,ordered j (by omega)]) ge

end MathlibExt.Probability
