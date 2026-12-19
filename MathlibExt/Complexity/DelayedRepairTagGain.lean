/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Five equally likely omissions maximize the benefit of waiting for the second repair tag.**
One of $n\ge5$ ordinary names is missing. Each other name occurs once and two repair
tags arrive in the same uniformly random order. At either the first or the second tag,
write the highest-priority ordinary name not seen so far. Order the names by nonincreasing
omission probability, allowing zero probabilities and arbitrary tie order. Relative to
the $j$ higher-priority names, the two tag positions form a uniform pair $i<l$ among
$j+2$ positions, counted from zero. The first-tag guess is correct if $i=j$, and the
second-tag guess if $l=j+1$. Moving the guess to the second tag improves success by at
most $37/150$. Equality holds exactly for an omission uniform on the first five names,
with every remaining name certain to appear.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the finite sampling model. The
shuffled-tag comparison and the sharp omission-law optimum are proved here. -/
theorem delayed_repair_tag_gain (n : ℕ) (hn : 5 ≤ n) (p : ℕ → ℝ)
    (nn : ∀ j, 0 ≤ p j) (sorted : Antitone p) (mass : ∑ j ∈ range n, p j = 1) :
    let hit := fun (late : Bool) (j : ℕ) =>
      (∑ l∈range (j+2),∑ i∈range l,if (if late then l=j+1 else i=j) then (1:ℝ) else 0)/
        ((j+2).choose 2:ℝ)
    let gain := (∑ j∈range n,p j*hit true j)-(∑ j∈range n,p j*hit false j)
    gain≤37/150 ∧ (gain=37/150 ↔ ∀ j<n,p j=if j<5 then 1/5 else 0) := by
  intro hit gain
  let w := fun j : ℕ => 2*(j:ℝ)/((j+1)*(j+2))
  have early j : (∑ l∈range (j+2),∑ i∈range l,if i=j then (1:ℝ) else 0)=1 := by
    simp only [sum_ite_eq',mem_range]; rw [sum_range_succ]
    have e : (∑ l∈range (j+1),if j<l then (1:ℝ) else 0)=0 := sum_eq_zero fun i hi => by
      have le := mem_range_succ_iff.mp hi; rw [ite_eq_right (not_lt.mpr le)]
    rw [e,ite_eq_left (by omega),zero_add]
  have late j : (∑ l∈range (j+2),∑ _i∈range l,if l=j+1 then (1:ℝ) else 0)=(j:ℝ)+1 := by
    simp [sum_ite_irrel]
  have rate j : hit true j-hit false j=w j := by
    dsimp only [hit]
    simp only [Bool.false_eq_true,ite_true,ite_false,late,early,Nat.cast_choose_two]
    push_cast; dsimp only [w]
    rw [show (j:ℝ)+2-1=j+1 by ring]
    field_simp [show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity]; ring
  have form : gain=∑ j∈range n,p j*w j := by
    dsimp only [gain]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro j _; rw [←mul_sub,rate]
  let C : ℝ := 37/150; let d := fun j => p j*(C-w j)
  have slack : (∑ j∈range n,d j)=C-gain := by
    dsimp only [d]; simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,mass,one_mul,form]
  have head : (∑ j∈range 5,d j)=(37*(p 0-p 1)+24*(p 1-p 2)+11*(p 2-p 3)+3*(p 3-p 4))/150 := by
    norm_num [sum_range_succ,d,w,C]; ring
  have s0 := sorted (by decide : 0≤1); have s1 := sorted (by decide : 1≤2)
  have s2 := sorted (by decide : 2≤3); have s3 := sorted (by decide : 3≤4)
  have pos : 0≤∑ j∈range 5,d j := by rw [head]; linarith
  have far j (hj : 5≤j) : w j<C := by
    have lower : (5:ℝ)≤j := by exact_mod_cast hj
    dsimp only [w,C]; rw [div_lt_iff₀ (by positivity)]
    nlinarith only [sq_nonneg ((j:ℝ)-5),lower]
  let tail := range n \ range 5
  have non j (hj : j∈tail) : 0≤d j :=
    mul_nonneg (nn j) (sub_nonneg.mpr (far j (Nat.le_of_not_gt fun h =>
      (mem_sdiff.mp hj).2 (mem_range.mpr h))).le)
  have low : 0≤∑ j∈tail,d j := sum_nonneg non
  have parts : (∑ j∈tail,d j)+(∑ j∈range 5,d j)=∑ j∈range n,d j := sum_sdiff (range_mono hn)
  have bound : gain≤C := by linarith only [parts,pos,low,slack]
  refine ⟨bound,?_⟩; constructor
  · intro eq; change gain=C at eq
    have h0 : (∑ j∈range 5,d j)=0 := by linarith only [eq,slack,parts,pos,low]
    have t0 : (∑ j∈tail,d j)=0 := by linarith only [eq,slack,parts,h0]
    have zero j (hj : j∈tail) : p j=0 := by
      have q := (sum_eq_zero_iff_of_nonneg non).mp t0 j hj
      have l : 5≤j := Nat.le_of_not_gt fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h)
      exact (mul_eq_zero.mp q).resolve_right (sub_pos.mpr (far j l)).ne'
    have ps := sum_sdiff (f:=p) (range_mono hn); change (∑ j∈tail,p j)+_= _ at ps
    rw [sum_eq_zero zero,zero_add,mass] at ps
    norm_num [sum_range_succ] at ps; rw [head] at h0
    have vals : p 0=1/5 ∧ p 1=1/5 ∧ p 2=1/5 ∧ p 3=1/5 ∧ p 4=1/5 := by
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    intro j jn; split_ifs with jl
    · interval_cases j <;> tauto
    · exact zero j (mem_sdiff.mpr ⟨mem_range.mpr jn,fun e => jl (mem_range.mp e)⟩)
  · intro eq
    have ej j (hj : j<5) : p j=1/5 := by rw [eq j (lt_of_lt_of_le hj hn),ite_eq_left hj]
    have e : (∑ j∈tail,d j)=0 := sum_eq_zero fun j hj => by
      have h := mem_sdiff.mp hj; have l : ¬j<5 := fun z => h.2 (mem_range.mpr z)
      simp only [d,eq j (mem_range.mp h.1),ite_eq_right l,zero_mul]
    rw [head,ej 0 (by decide),ej 1 (by decide),ej 2 (by decide),ej 3 (by decide),
      ej 4 (by decide)] at parts
    change gain=C; linarith only [parts,slack,e]

end MathlibExt.Probability
