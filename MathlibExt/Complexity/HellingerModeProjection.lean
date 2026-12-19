/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

/-- **The Hellinger-nearest law with a designated modal letter.**
A finite alphabet law has positive masses $p_i$. Among laws making a designated letter
at least as likely as each other letter, the unique nearest law in Hellinger distance
is obtained from the square roots of the masses. Raise the designated root to the
balancing level and cap all competing roots there, then normalize the squared entries.
The maximum square-root affinity is the Euclidean norm of the capped vector.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, equips functions on a finite positive law with
their weighted inner product. The closest categorical law with a prescribed modal label in
square-root probability coordinates is proved here. -/
theorem hellinger_mode_projection {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (j : I)
    (hp : ∀ i, 0 < p i) (unit : ∑ i, p i = 1) :
    let u := fun i => sqrt (p i)
    let exc := fun (t : ℝ) => ∑ i,if i=j then 0 else max (u i-t) 0
    let v := fun t i => if i=j then t else min (u i) t
    let N := fun t => sqrt (∑ i,(v t i)^2); let best := fun t i => (v t i/N t)^2
    let ok := fun (q : I → ℝ) => (∀ i,0≤q i) ∧ (∑ i,q i)=1 ∧ ∀ i,q i≤q j
    let aff := fun (q : I → ℝ) => ∑ i,u i*sqrt (q i)
    ∃ t>0, (∀ s,s-u j=exc s ↔ s=t) ∧ ok (best t) ∧ aff (best t)=N t ∧
      ∀ q,ok q → aff q≤N t ∧ (aff q=N t ↔ q=best t) := by
  classical
  intro u exc v N best ok aff
  have pu i : 0<u i := sqrt_pos.mpr (hp i)
  have ub i : u i≤1 := by
    apply (sq_le_sq₀ (pu i).le zero_le_one).mp; rw [show (u i)^2=p i from sq_sqrt (hp i).le]
    linarith only [single_le_sum (fun k _ => (hp k).le) (mem_univ i),unit]
  have nn t : 0≤exc t :=
    sum_nonneg (fun i _ => by split_ifs <;> first | exact le_rfl | exact le_max_right ..)
  have anti : Antitone exc := by
    intro s t st; apply sum_le_sum; intro i _; split_ifs; · exact le_rfl
    exact max_le_max_right 0 (sub_le_sub_left st _)
  let F := fun t => t-u j-exc t
  have inc : StrictMono F := by
    intro a b h; dsimp only [F]; linarith only [h,anti h.le]
  have e1 : exc 1=0 := by
    apply sum_eq_zero; intro i _; split_ifs
    · rfl
    · exact max_eq_right (sub_nonpos.mpr (ub i))
  have ct : Continuous F := by
    apply Continuous.sub (by fun_prop); apply continuous_finsetSum; intro i _
    by_cases h : i=j <;> simp only [h,ite_true,ite_false] <;> fun_prop
  obtain ⟨t,box,z⟩ := intermediate_value_Icc (ub j) ct.continuousOn
    ⟨show F (u j)≤0 by dsimp only [F]; linarith only [nn (u j)],show 0≤F 1 by
      dsimp only [F]; rw [e1]; linarith only [ub j]⟩
  have bal : t-u j=exc t := sub_eq_zero.mp z; have pt := (pu j).trans_le box.1
  have pj : v t j=t := by simp [v]
  have pv i : 0<v t i := by
    dsimp only [v]; split_ifs
    · exact pt
    · exact lt_min (pu i) pt
  have pn : 0<N t := sqrt_pos.mpr ((sq_pos_of_pos (pv j)).trans_le
    (single_le_sum (fun i _ => sq_nonneg (v t i)) (mem_univ j)))
  have sqn : (N t)^2=∑ i,(v t i)^2 := sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  have norm : (∑ i,best t i)=1 := by
    dsimp only [best]; simp_rw [div_pow,←sum_div,←sqn,div_self (sq_pos_of_pos pn).ne']
  have modal i : v t i≤t := by
    dsimp only [v]; split_ifs
    · exact le_rfl
    · exact min_le_right ..
  have feasible : ok (best t) := ⟨fun _ => sq_nonneg _,norm,fun i =>
    (sq_le_sq₀ (div_pos (pv i) pn).le (div_pos (pv j) pn).le).mpr
      (div_le_div_of_nonneg_right ((modal i).trans_eq pj.symm) pn.le)⟩
  let w := fun i => if i=j then 0 else max (u i-t) 0
  have split i : u i-v t i=w i-(if i=j then exc t else 0) := by
    by_cases eq : i=j; · subst i; simp [v,w,←bal]
    simp only [v,w,ite_eq_right eq,sub_zero]; rcases le_total (u i) t with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  have residual (x : I → ℝ) : (∑ i,(u i-v t i)*x i)=∑ i,w i*(x i-x j) := by
    simp_rw [split,sub_mul,sum_sub_distrib,ite_mul,zero_mul,mul_sub,sum_sub_distrib,←sum_mul]
    simp [exc,w]
  have ortho : (∑ i,(u i-v t i)*v t i)=0 := by
    rw [residual]; apply sum_eq_zero; intro i _; by_cases h : i=j; · simp [h]
    rcases le_total (u i) t with a|a
    · simp [w,h,max_eq_right (sub_nonpos.mpr a)]
    · simp [v,h,min_eq_right a]
  have val : aff (best t)=N t := by
    dsimp only [aff,best]; simp_rw [sqrt_sq (div_pos (pv _) pn).le,←mul_div_assoc,←sum_div]
    apply (div_eq_iff pn.ne').mpr; simp_rw [sub_mul,sum_sub_distrib,←sq] at ortho
    rw [←sq, sqn]; exact sub_eq_zero.mp ortho
  refine ⟨t,pt,fun s => ⟨fun e => inc.injective ((sub_eq_zero.mpr e).trans z.symm),
    fun e => e ▸ bal⟩,
    feasible,val,fun q hq => ?_⟩
  let x := fun i => sqrt (q i); have xx i : (x i)^2=q i := sq_sqrt (hq.1 i)
  have neg : (∑ i,(u i-v t i)*x i)≤0 := by
    rw [residual]; apply sum_nonpos; intro i _; apply mul_nonpos_of_nonneg_of_nonpos
    · dsimp only [w]; split_ifs; · exact le_rfl
      exact le_max_right ..
    · exact sub_nonpos.mpr (sqrt_le_sqrt (hq.2.2 i))
  let V := ∑ i,v t i*x i
  have gap : (∑ i,(N t*x i-v t i)^2)=2*N t*(N t-V) := by
    have cell i : (N t*x i-v t i)^2=(N t)^2*q i-2*N t*(v t i*x i)+(v t i)^2 := by rw [←xx]; ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,hq.2.1,←sqn]; dsimp only [V]; ring
  have bound : V≤N t := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (gap ▸ sum_nonneg (fun i _ => sq_nonneg (N t*x i-v t i))) (by positivity))
  have av : aff q≤V := by simp_rw [sub_mul,sum_sub_distrib] at neg; exact sub_nonpos.mp neg
  refine ⟨av.trans bound,⟨fun e => ?_,fun eq => eq ▸ val⟩⟩
  have ve := le_antisymm bound (e ▸ av); rw [ve,sub_self,mul_zero] at gap
  funext i; have same := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (N t*x i-v t i))).mp gap i (mem_univ i)))
  have frac : x i=v t i/N t := (eq_div_iff pn.ne').mpr (by linarith only [same])
  rw [←xx,frac]

end MathlibExt.Probability
