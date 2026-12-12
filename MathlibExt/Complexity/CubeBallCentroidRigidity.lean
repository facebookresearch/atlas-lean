/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

/-- **At full-ball sizes, total absolute coordinate bias is largest exactly for Hamming balls.**
Encode a vertex by its subset of positive bits and sum each coordinate sign over an event.
For sets with the size of a closed radius-$k$ Hamming ball, the sum of the absolute coordinate
totals is maximal just at the balls. Choose a center according to the signs of the totals,
including a positive bit at a zero total. The number of sites in the symmetric difference
from that center’s ball is at most the deficit from the largest bias sum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.42, p. 139, concerns the centroid of a cube set and its
Fourier coefficients. At a full Hamming ball cardinality, the sharp sum of absolute coordinate
biases, all equality cases and a distance-to-ball deficit bound are proved here. -/
theorem cube_ball_centroid_rigidity (n k : ℕ) :
    let B := fun z : (Finset (Fin n)) => univ.filter fun x : (Finset (Fin n)) => (x ∆ z).card≤k
    let s := fun (x : (Finset (Fin n))) i => if i∈x then (1:ℝ) else -1
    let b := fun (A : Finset (Finset (Fin n))) i => ∑ x∈A,s x i
    let L := fun A => ∑ i : Fin n,|b A i|
    let center := fun A => univ.filter fun i : Fin n => 0≤b A i
    (∀ z,L (B z)=L (B ∅)) ∧ ∀ A : Finset (Finset (Fin n)),A.card=(B ∅).card →
      ((A ∆ B (center A)).card:ℝ)≤L (B ∅)-L A ∧ (L A=L (B ∅) ↔ ∃ z,A=B z) := by
  classical
  intro B s b L center
  let d := fun (x z : (Finset (Fin n))) => (x ∆ z).card
  let score := fun (z x : (Finset (Fin n))) => (n:ℝ)-2*d x z
  let E := fun (A : Finset (Finset (Fin n))) z => ∑ x∈A,score z x
  have bits x z i : s z i*s x i=1-2*(if i∈x ∆ z then (1:ℝ) else 0) := by
    by_cases a : i∈x <;> by_cases b : i∈z <;> norm_num [s,symmDiff,a,b]
  have inner z x : (∑ i,s z i*s x i)=score z x := by
    simp_rw [bits,sum_sub_distrib,←mul_sum]; simp [score,d]
  have lin A z : E A z=∑ i,s z i*b A i := by
    dsimp only [E,b]; simp_rw [←inner,mul_sum]; rw [sum_comm]
  have best A : E A (center A)=L A := by
    rw [lin]; apply sum_congr rfl; intro i _; by_cases pos : 0≤b A i
    · simp [s,center,pos,abs_of_nonneg pos]
    · simp [s,center,pos,abs_of_neg (lt_of_not_ge pos)]
  have le A z : E A z≤L A := by
    rw [lin]; apply sum_le_sum; intro i _
    dsimp only [s]; split_ifs <;> simp [le_abs_self,neg_le_abs]
  have ballSum (g : ℕ → ℝ) z : (∑ x∈B z,g (d x z))=∑ x∈B ∅,g (d x ∅) := by
    let e : (Finset (Fin n)) ≃ (Finset (Fin n)) :=
      ⟨(· ∆ z),(· ∆ z),symmDiff_left_involutive z,symmDiff_left_involutive z⟩
    dsimp only [B]; simp only [sum_filter]; apply Fintype.sum_equiv e; intro x
    change (if (x ∆ z).card≤k then g (x ∆ z).card else 0)=
      (if ((x ∆ z) ∆ ∅).card≤k then g ((x ∆ z) ∆ ∅).card else 0)
    have empty (U : Finset (Fin n)) : U ∆ ∅=U := by ext; simp [symmDiff]
    rw [empty]
  have card z : (B z).card=(B ∅).card := by
    exact_mod_cast (show ((B z).card:ℝ)=(B ∅).card
      by simpa using ballSum (fun _ => (1:ℝ)) z)
  have same z : E (B z) z=E (B ∅) ∅ := ballSum (fun h => (n:ℝ)-2*h) z
  have diff A z (sz : A.card=(B ∅).card) : ((A ∆ B z).card:ℝ)≤E (B z) z-E A z := by
    let cut := (n:ℝ)-2*k-1
    have each (x : (Finset (Fin n))) : (if x∈A ∆ B z then (1:ℝ) else 0)≤
        (if x∈B z then score z x-cut else 0)-(if x∈A then score z x-cut else 0) := by
      have bz : x∈B z ↔ d x z≤k := by simp [B,d]
      by_cases ins : x∈B z <;> by_cases ina : x∈A <;> simp [symmDiff,ins,ina]
      · dsimp only [score,cut]; have bound : (d x z:ℝ)≤k := by exact_mod_cast bz.mp ins
        linarith
      · dsimp only [score,cut]; have bound : (k:ℝ)+1≤d x z := by
          exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (mt bz.mpr ins))
        linarith
    have tot := sum_le_sum (s := univ) (fun x _ => each x)
    simp only [sum_sub_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul] at tot
    change _≤_; have eq := sz.trans (card z).symm
    simpa only [eq,sub_sub_sub_cancel_right,mul_one,E] using tot
  have maxball z : L (B z)=E (B ∅) ∅ := by
    apply le_antisymm _ ((same z) ▸ le (B z) z)
    have bound := diff (B z) (center (B z)) (card z)
    rw [same,best] at bound
    linarith only [bound,Nat.cast_nonneg ((B z ∆ B (center (B z))).card) (α := ℝ)]
  refine ⟨fun z => (maxball z).trans (maxball ∅).symm,?_⟩; intro A sz
  have gap := diff A (center A) sz; rw [same,best,←maxball ∅] at gap
  refine ⟨gap,⟨?_,?_⟩⟩
  · intro eq; rw [eq,sub_self] at gap
    have zero : (A ∆ B (center A)).card=0 := by
      exact_mod_cast (le_antisymm gap (Nat.cast_nonneg _))
    exact ⟨_,symmDiff_eq_bot.mp (card_eq_zero.mp zero)⟩
  · rintro ⟨z,rfl⟩; rw [maxball,maxball]

end BooleanCube
