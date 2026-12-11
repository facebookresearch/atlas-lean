/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Filter
open scoped Topology BigOperators

/-- **Additive triangles in the error set give the exact linearity-test rejection count.**
On a binary vector space of size $N=2^n$, let a Boolean table differ from a linear form
on an error set of density $d$. Write $t$ for the probability that independent uniform
$x,y$ and their sum all lie in the set. The rejection probability is $3d-6d^2+4t$.
A single error away from zero gives $t=0$. An error at zero instead gives $t=1/N^2$.
For a single nonzero error the ratio of rejection to its density tends to three.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.28(c), p. 38, which asks why the leading coefficient three in
the small-distance rejection bound cannot be increased. The exact finite rejection formula in
terms of the error set’s additive triangles, and its single-error specialization distinguishing
the origin, are proved here. -/
theorem sparse_parity_blr_count (n : ℕ) (L : (Fin n → ZMod 2) →+ ZMod 2)
    (E : Finset (Fin n → ZMod 2)) :
    let e := fun x => if x∈E then (1:ℝ) else 0
    let f := fun x => L x + if x∈E then (1:ZMod 2) else 0
    let d := (E.card:ℝ)/2^n
    let t := 𝔼 x,𝔼 y,e x*e y*e (x+y)
    let r := 𝔼 x,𝔼 y,if f x+f y≠f (x+y) then (1:ℝ) else 0
    r=3*d-6*d^2+4*t ∧ (∀ z,E={z} → t=(if z=0 then d^2 else 0)) ∧
      Tendsto (fun m : ℕ => 3-6/(2:ℝ)^m) atTop (𝓝 3) := by
  classical
  intro e f d t r
  have avg : (𝔼 x,e x)=d := by dsimp [e,d]; rw [Fintype.expect_eq_sum_div_card]; simp
  have add (x : Fin n → ZMod 2) : (𝔼 y,e (x+y))=d :=
    (Fintype.expect_equiv (Equiv.addLeft x) _ e (fun _ => rfl)).trans avg
  have xy : (𝔼 x,𝔼 y,e x*e y)=d^2 := by simp_rw [← mul_expect,avg,← expect_mul,avg,sq]
  have xz : (𝔼 x,𝔼 y,e x*e (x+y))=d^2 := by simp_rw [← mul_expect,add,← expect_mul,avg,sq]
  have yz : (𝔼 x,𝔼 y,e y*e (x+y))=d^2 := by
    rw [expect_comm]; simpa only [add_comm] using xz
  have bits x y : (if f x+f y≠f (x+y) then (1:ℝ) else 0)=
      e x+e y+e (x+y)-2*(e x*e y+e x*e (x+y)+e y*e (x+y))+4*(e x*e y*e (x+y)) := by
    by_cases hx : x∈E <;> by_cases hy : y∈E <;> by_cases hz : x+y∈E
    all_goals simp only [f,e,hx,hy,hz,map_add,ite_true,ite_false]
    all_goals norm_num
    all_goals grind [show (1:ZMod 2)+1=0 by decide]
  constructor
  · dsimp only [r,t]; simp_rw [bits,expect_add_distrib,expect_sub_distrib,← mul_expect]
    simp only [expect_add_distrib,Fintype.expect_const,avg,add,xy,xz,yz]
    ring
  constructor
  · intro z hz; have single x : e x=(if x=z then 1 else 0) := by simp [e,hz]
    by_cases zero : z=0
    · subst z; rw [ite_eq_left rfl,← xy]; dsimp only [t]; apply expect_congr rfl; intro x _
      apply expect_congr rfl; intro y _; simp_rw [single]; split_ifs <;> simp_all
    · rw [ite_eq_right zero]; dsimp only [t]; have vanish x y : e x*e y*e (x+y)=0 := by
        simp_rw [single]; split_ifs <;> simp_all
      simp_rw [vanish]; simp
  · have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    have h := decay.const_mul 6
    simpa [div_pow,div_eq_mul_inv] using h.const_sub (3:ℝ)

end MathlibExt.Complexity
