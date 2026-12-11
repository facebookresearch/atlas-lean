/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

private lemma topSet {I : Type*} [Fintype I] (v : I → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card I) : ∃ S : Finset I, S.card=k ∧ ∀ i∈S,∀ j∉S,v j≤v i := by
  classical
  have hn := (powersetCard_nonempty.mpr (show k ≤ (univ : Finset I).card by simpa using hk))
  obtain ⟨S,hs,maxi⟩ := exists_max_image _ (fun T => ∑ i∈T,v i) hn
  refine ⟨S,(mem_powersetCard.mp hs).2,?_⟩; intro i hi j hj
  let T := insert j (S.erase i)
  have jn : j∉S.erase i := fun h => hj (mem_of_mem_erase h)
  have mem : T∈(univ : Finset I).powersetCard k := by
    apply mem_powersetCard.mpr; refine ⟨subset_univ _,?_⟩
    rw [show T=insert j (S.erase i) from rfl,card_insert_of_notMem jn,card_erase_of_mem hi]
    have := (mem_powersetCard.mp hs).2; have := card_pos.mpr ⟨i,hi⟩; omega
  have h := maxi T mem; change (∑ t∈insert j (S.erase i),v t) ≤ _ at h
  rw [sum_insert jn,← add_sum_erase S v hi] at h; linarith

/-- **A fixed-mass fractional score can be rounded without decreasing quadratic stability.**
Let $K$ be any real symmetric positive semidefinite array on a finite set, and let $f_i$
lie between zero and one with integer sum $k$. There is a $k$-element set $S$ such that
its indicator has quadratic form at least $f^TKf$. It may be chosen among the $k$ largest
coordinates of $Kf$, including ties. This is a finite equal-cell rounding statement;
there is no limiting assertion about measurable Gaussian sets.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.25, pp. 374–375, which asks to pass a Gaussian fixed-volume
stability bound from indicators to fractional scores. Here an exact rounding theorem on equally
weighted finite cells with integral total mass is proved, for every symmetric positive
semidefinite kernel. The atomless approximation and Borell theorem are not claimed. -/
theorem fixed_mass_kernel_purification {I : Type*} [Fintype I] (K : I → I → ℝ)
    (sym : ∀ i j, K i j = K j i) (psd : ∀ x : I → ℝ, 0 ≤ ∑ i,∑ j,x i*K i j*x j)
    (f : I → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (mass : (∑ i,f i) = k) :
    let v := fun i => ∑ j,K i j*f j
    ∃ S : Finset I, S.card=k ∧ (∀ i∈S,∀ j∉S,v j≤v i) ∧
      (∑ i,∑ j,f i*K i j*f j) ≤ ∑ i∈S,∑ j∈S,K i j := by
  classical
  intro v; have hk : k≤Fintype.card I := by
    have h := sum_le_sum (s := univ) fun i _ => (hf i).2; simpa [mass] using h
  obtain ⟨S,card,top⟩ := topSet v hk
  refine ⟨S,card,top,?_⟩; let a i : ℝ := if i∈S then 1 else 0
  let d i := a i-f i
  have sa : (∑ i,a i)=(k:ℝ) := by simp [a,card]
  have sd : (∑ i,d i)=0 := by dsimp only [d]; rw [sum_sub_distrib,sa,mass,sub_self]
  have gain : 0≤∑ i,d i*v i := by
    rcases S.eq_empty_or_nonempty with empty|ne
    · have z : (∑ i,f i)=0 := by simpa only [← card,empty,card_empty,Nat.cast_zero] using mass
      have vanish i := (sum_eq_zero_iff_of_nonneg (fun j _ => (hf j).1)).mp z i (mem_univ _)
      simp [d,a,empty,vanish]
    · obtain ⟨m,hm,low⟩ := exists_min_image S v ne
      have t := sum_nonneg (s := univ) (f := fun i => d i*(v i-v m)) fun i _ => by
        by_cases h : i∈S
        · exact mul_nonneg (by simpa [d,a,h] using sub_nonneg.mpr (hf i).2)
            (sub_nonneg.mpr (low i h))
        · exact mul_nonneg_of_nonpos_of_nonpos (by simp [d,a,h,(hf i).1])
            (sub_nonpos.mpr (top m hm i h))
      simpa only [mul_sub,sum_sub_distrib,← sum_mul,sd,zero_mul,sub_zero] using t
  have cross : (∑ i,∑ j,f i*K i j*d j)=∑ i,∑ j,d i*K i j*f j := by
    rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; rw [sym j i]; ring
  have cross' : (∑ i,∑ j,d i*K i j*f j)=∑ i,d i*v i := by dsimp [v]; simp_rw [mul_assoc,mul_sum]
  have irr i : d i+f i=a i := by dsimp [d]; ring
  have decomp (i j : I) : a i*K i j*a j =
      f i*K i j*f j + (f i*K i j*d j + d i*K i j*f j) +d i*K i j*d j := by
    rw [← irr i,← irr j]; ring
  have eq : (∑ i,∑ j,a i*K i j*a j) = ∑ i∈S,∑ j∈S,K i j := by simp [a,ite_mul,mul_ite]
  rw [← eq]; simp_rw [decomp,sum_add_distrib,cross,cross']; linarith only [gain,psd d]

end MathlibExt.Complexity
