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

/-- **Nearest law constant within each row in total variation.**
A finite probability table has equally many entries per row, at least two. Sort each
row in increasing order, and sum down each rank column. Two consecutive column sums
bracket the reciprocal row width. A row-constant law is nearest precisely when each
row height lies between those two order statistics of that row. In particular an
optimal law exists, even though the row masses are not fixed in advance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses a full-support finite reference law and its
product space. The total-variation projection onto conditionally uniform rows is proved here. -/
theorem row_uniform_variation {I : Type*} [Fintype I] (n : ℕ) (p : I → Fin (n + 2) → ℝ)
    (np : ∀ i j, 0 ≤ p i j) (order : ∀ i, Monotone (p i)) (sum : (∑ i, ∑ j, p i j) = 1) :
    let m := (n:ℝ)+2
    let good := fun a : I → ℝ => (∀ i,0≤a i) ∧ m*(∑ i,a i)=1
    let tv := fun a : I → ℝ => (∑ j,∑ i,|a i-p i j|)/2
    ∃ k : Fin (n+1), (∑ i,p i k.castSucc)≤1/m ∧ 1/m≤(∑ i,p i k.succ) ∧
      ∃ a,good a ∧ (∀ b,good b → tv a≤tv b) ∧ ∀ b,good b →
        (tv b=tv a ↔ ∀ i,p i k.castSucc≤b i ∧ b i≤p i k.succ) := by
  classical
  intro m good tv
  let M := fun j => ∑ i,p i j
  have pm : 0<m := by dsimp only [m]; positivity
  have mono : Monotone M := fun i j h => sum_le_sum (fun l _ => order l h)
  have total : (∑ j,M j)=1 := by dsimp only [M]; rw [sum_comm,sum]
  have l : M 0≤1/m := by
    apply (le_div_iff₀ pm).mpr
    have h := sum_le_sum (s := (univ : Finset (Fin (n+2)))) (fun j _ => mono (Fin.zero_le j))
    rw [total] at h; simpa [m,mul_comm] using h
  have u : 1/m≤M (Fin.last (n+1)) := by
    apply (div_le_iff₀ pm).mpr
    have h := sum_le_sum (s := (univ : Finset (Fin (n+2)))) (fun j _ => mono (Fin.le_last j))
    rw [total] at h; simpa [m,mul_comm] using h
  let F := univ.filter (fun j : Fin (n+2) => M j≤1/m)
  have nf : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,l⟩⟩
  let z := F.max' nf; have hz : M z≤1/m := (mem_filter.mp (max'_mem _ nf)).2
  have cut : ∃ k : Fin (n+1), M k.castSucc≤1/m ∧ 1/m≤M k.succ := by
    by_cases eq : z=Fin.last (n+1)
    · exact ⟨Fin.last n,(mono (Fin.le_last _)).trans (eq ▸ hz),u⟩
    · let k : Fin (n+1) := ⟨z.val,by have := z.isLt; have := Fin.val_ne_of_ne eq; simp at *; omega⟩
      refine ⟨k,hz,?_⟩; by_contra! h; have b := le_max' F k.succ (mem_filter.mpr ⟨mem_univ _,h.le⟩)
      change k.val+1≤z.val at b; dsimp only [k] at b; omega
  obtain ⟨k,lk,uk⟩ := cut
  let v := M k.succ-M k.castSucc
  let t := if v=0 then 0 else (1/m-M k.castSucc)/v
  have nv : 0≤v := sub_nonneg.mpr (mono (Fin.castSucc_le_succ k))
  have tr : t∈Set.Icc (0:ℝ) 1 ∧ t*v=1/m-M k.castSucc := by
    by_cases eq : v=0
    · have same : M k.succ=M k.castSucc := sub_eq_zero.mp eq
      rw [show t=0 by simp [t,eq]]; refine ⟨by norm_num,?_⟩; rw [zero_mul]; linarith only [same,lk,
        uk]
    · have pos := nv.lt_of_ne (Ne.symm eq); rw [show t=(1/m-M k.castSucc)/v from ite_eq_right eq]
      exact ⟨⟨div_nonneg (sub_nonneg.mpr lk) pos.le,(div_le_one pos).mpr (by dsimp [v]; linarith)⟩,
        div_mul_cancel₀ _ eq⟩
  let a := fun i => p i k.castSucc+t*(p i k.succ-p i k.castSucc)
  have band i : p i k.castSucc≤a i ∧ a i≤p i k.succ := by
    have nn := sub_nonneg.mpr (order i (Fin.castSucc_le_succ k)); dsimp only [a]; constructor
    · linarith only [mul_nonneg tr.1.1 nn]
    · linarith only [mul_le_of_le_one_left nn tr.1.2]
  have ga : good a := by
    refine ⟨fun i => (np i _).trans (band i).1,?_⟩; dsimp only [a]
    rw [sum_add_distrib,←mul_sum,sum_sub_distrib]
    change m*(M k.castSucc+t*v)=1; rw [tr.2]; field_simp; ring
  let line := fun (b : I → ℝ) (j : Fin (n+2)) i => if j≤k.castSucc then b i-p i j else p i j-b i
  have lower b j i : line b j i≤|b i-p i j| := by
    dsimp only [line]; split_ifs
    · exact le_abs_self _
    · linarith only [neg_abs_le (b i-p i j)]
  have contact (b : I → ℝ) : (∀ j i,line b j i=|b i-p i j|) ↔ ∀ i,
    p i k.castSucc≤b i ∧ b i≤p i k.succ := by
    constructor
    · intro h i; have low := h k.castSucc i; have high := h k.succ i
      simp only [line,le_rfl,ite_true] at low
      simp only [line,not_le.mpr (Fin.castSucc_lt_succ (i := k)),ite_false] at high
      constructor
      · linarith only [low,abs_nonneg (b i-p i k.castSucc)]
      · linarith only [high,abs_nonneg (b i-p i k.succ)]
    · intro h j i; dsimp only [line]; split_ifs with e
      · exact (abs_of_nonneg (sub_nonneg.mpr ((order i e).trans (h i).1))).symm
      · have ge : k.succ≤j := by change k.val+1≤j.val; exact Nat.lt_of_not_ge e
        rw [abs_of_nonpos (sub_nonpos.mpr ((h i).2.trans (order i ge)))]; ring
  have bound b (gb : good b) : tv a≤tv b ∧ (tv b=tv a ↔ ∀ i,
    p i k.castSucc≤b i ∧ b i≤p i k.succ) := by
    have sm : (∑ i,b i)=∑ i,a i := mul_left_cancel₀ pm.ne' (gb.2.trans ga.2.symm)
    have row j : (∑ i,line b j i)=∑ i,line a j i := by
      dsimp only [line]; split_ifs <;> rw [sum_sub_distrib,sum_sub_distrib,sm]
    have e := (contact a).mpr band
    have id : 2*(tv b-tv a)=∑ j,∑ i,(|b i-p i j|-line b j i) := by
      dsimp only [tv]; simp_rw [sum_sub_distrib,row,e]; ring
    have nn j i := sub_nonneg.mpr (lower b j i)
    have nnrow j := sum_nonneg (s := univ) (fun i _ => nn j i)
    refine ⟨by linarith only [id,sum_nonneg (s := univ) (fun j _ => nnrow j)],?_⟩
    constructor
    · intro same; apply (contact b).mp; intro j i; rw [same,sub_self,mul_zero] at id
      have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => nnrow j)).mp id.symm j (mem_univ _)
      exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => nn j i)).mp zero i (mem_univ
        _))).symm
    · intro ok; have z := (contact b).mpr ok; simp_rw [z,sub_self,sum_const_zero] at id; linarith
  exact ⟨k,lk,uk,a,ga,fun b gb => (bound b gb).1,fun b gb => (bound b gb).2⟩

end MathlibExt.Probability
