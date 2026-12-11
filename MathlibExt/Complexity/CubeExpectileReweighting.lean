/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The upper expectile is exactly the largest mean under bounded likelihood reweighting.**
Start with a probability mass $p$ and a real score on the cube. Multiply each mass by any
factor in $[1,K]$, $K\ge1$, and renormalize. The largest resulting mean is the unique $t$
where $K$ times the mean positive excess above $t$ equals the mean shortfall below $t$.
At every positive-mass site strictly above this cutoff an optimizer uses $K$, and strictly
below it uses one. A tie allows every permissible factor. The exact mean loss is the
weighted mismatch against these two endpoint choices divided by the new total mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, describes expectations under a cube density. The
maximum reweighted mean under a bound on the ratio of importance weights, its unique balance
root and all extremizers are proved here. -/
theorem cube_expectile_reweighting {n : ℕ} (p f : BoolCube n → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (nn : ∀ x, 0 ≤ p x) (mass : (∑ x, p x) = 1) :
    let good := fun w : BoolCube n → ℝ => ∀ x,w x∈Set.Icc 1 K
    let Z := fun w : BoolCube n → ℝ => ∑ x,p x*w x
    let mean := fun w => (∑ x,p x*w x*f x)/Z w
    let hi := fun t x => if t<f x then K else 1
    let balance := fun t => ∑ x,p x*(K*max (f x-t) 0-max (t-f x) 0)
    ∃ t, (∀ s,balance s=0 ↔ s=t) ∧ IsGreatest {v | ∃ w,good w ∧ mean w=v} t ∧
      ∀ w,good w → t-mean w=(∑ x,p x*((hi t x-w x)*(f x-t)))/Z w ∧
        (mean w=t ↔ ∀ x,0<p x → (t<f x → w x=K) ∧ (f x<t → w x=1)) := by
  classical
  intro good Z mean hi balance
  let endpt := fun (A : Finset (BoolCube n)) x => if x∈A then K else 1
  have ok A : good (endpt A) := by intro x; dsimp only [endpt]; split_ifs <;> simp [hK]
  have den w (hw : good w) : 0<Z w := by
    have le : (∑ x,p x)≤Z w := sum_le_sum fun x _ => by
      simpa using mul_le_mul_of_nonneg_left (hw x).1 (nn x)
    linarith only [le,mass]
  have high s : good (hi s) := by intro x; dsimp only [hi]; split_ifs <;> simp [hK]
  have numerator w (hw : good w) : mean w*Z w=∑ x,p x*w x*f x := div_mul_cancel₀ _ (den _ hw).ne'
  have centered w (hw : good w) s : (∑ x,p x*w x*(f x-s))=(mean w-s)*Z w := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul]; rw [sub_mul,numerator w hw]; dsimp only [Z]; ring
  have point s w (hw : good w) x : 0≤(hi s x-w x)*(f x-s) := by
    dsimp only [hi]; split_ifs with lt
    · exact mul_nonneg (sub_nonneg.mpr (hw x).2) (sub_nonneg.mpr lt.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw x).1)
        (sub_nonpos.mpr (le_of_not_gt lt))
  have form s : balance s=∑ x,p x*hi s x*(f x-s) := by
    apply sum_congr rfl; intro x _; dsimp only [hi]; by_cases gt : s<f x
    · rw [ite_eq_left gt,max_eq_left (sub_nonneg.mpr gt.le),
        max_eq_right (sub_nonpos.mpr gt.le)]; ring
    · have lt := le_of_not_gt gt
      rw [ite_eq_right gt,max_eq_right (sub_nonpos.mpr lt),max_eq_left (sub_nonneg.mpr lt)]; ring
  obtain ⟨A,_,best⟩ := exists_max_image univ (fun A => mean (endpt A)) univ_nonempty
  let t := mean (endpt A)
  have hiIs s : hi s=endpt (univ.filter fun x => s<f x) := by funext x; simp [hi,endpt]
  have compare s w (hw : good w) : balance s-(mean w-s)*Z w=
      ∑ x,p x*((hi s x-w x)*(f x-s)) := by
    rw [form,←centered w hw s,←sum_sub_distrib]; apply sum_congr rfl; intro x _; ring
  have non s w hw := sum_nonneg (s := univ) (fun x _ => mul_nonneg (nn x) (point s w hw x))
  have le s : mean (hi s)≤t := hiIs s ▸ best _ (mem_univ _)
  have root : balance t=0 := by
    have lower := compare t _ (ok A); have b := non t _ (ok A); change balance t-(t-t)*_= _ at lower
    have up := centered (hi t) (high t) t; rw [←form] at up
    have sign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le t)) (den _ (high t)).le
    linarith only [lower,b,up,sign]
  have bound s (zero : balance s=0) w (hw : good w) : mean w≤s := by
    have val := compare s w hw; rw [zero,zero_sub] at val
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (by linarith only [non s w hw,val]) (den w hw))
  refine ⟨t,?_,⟨⟨endpt A,ok A,rfl⟩,fun _ ⟨w,hw,eq⟩ => eq ▸ bound t root w hw⟩,?_⟩
  · intro s; constructor
    · intro zero; have own := centered (hi s) (high s) s; rw [←form,zero] at own
      have e := (mul_eq_zero.mp own.symm).resolve_right (den _ (high s)).ne'
      exact le_antisymm (sub_eq_zero.mp e ▸ le s) (bound s zero _ (ok A))
    · rintro rfl; exact root
  · intro w hw; have eq := compare t w hw; rw [root,zero_sub,←neg_mul,neg_sub] at eq
    refine ⟨(eq_div_iff (den w hw).ne').mpr eq,?_⟩; constructor
    · intro e x px; rw [e,sub_self,zero_mul] at eq
      have term := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (nn x) (point t w hw x))).mp
        eq.symm x (mem_univ _)
      have z := (mul_eq_zero.mp term).resolve_left px.ne'; constructor <;> intro lt
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr lt.ne'))
          ▸ by simp [hi,lt])
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr lt.ne))
          ▸ by simp [hi,lt.not_gt])
    · intro ends; have z : (∑ x,p x*((hi t x-w x)*(f x-t)))=0 := by
        apply sum_eq_zero; intro x _; rcases (nn x).lt_or_eq with pos|zero
        · rcases lt_trichotomy (f x) t with lt|e|gt
          · simp [hi,lt.not_gt,(ends x pos).2 lt]
          · simp [e]
          · simp [hi,gt,(ends x pos).1 gt]
        · simp [←zero]
      rw [z] at eq; exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (den w hw).ne')).symm

end BooleanCube
