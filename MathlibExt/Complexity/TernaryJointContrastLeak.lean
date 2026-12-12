/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **Two ternary contrast blocks have an exact minimum joint cross-coefficient energy.**
In the centered two-dimensional contrast space of a ternary alphabet, let $b,e$ be the
cross coefficients of two symmetric tables and $h,k$ their half differences of diagonal
coefficients (second minus first). Rotate both tables by the same orthonormal basis.
Assume $bk\ne eh$, so the blocks do not commute. The lower root below is strictly
positive and is the exact amount of cross-coefficient energy that must remain.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 8.10, p. 209, chooses nonconstant orthogonal contrasts on three
letters. The sharp simultaneous rotation cost for two noncommuting symmetric contrast blocks is
proved here. -/
theorem ternary_joint_contrast_leak (b h e k : ℝ) (incompatible : b * k ≠ e * h) :
    let cross := fun (b h u v : ℝ) => b*(u^2-v^2)+2*h*u*v
    let cost := fun u v => (cross b h u v)^2+(cross e k u v)^2
    let A := b^2+e^2; let D := h^2+k^2; let B := b*h+e*k
    let disc := sqrt ((A-D)^2+(2*B)^2); let L := (A+D-disc)/2
    (∀ u v : ℝ,u^2+v^2=1 → L≤cost u v) ∧
      (∃ u v : ℝ,u^2+v^2=1 ∧ cost u v=L) ∧ 0<L := by
  intro cross cost A D B disc L
  have circle (x y : ℝ) (z : x^2+y^2=1) : ∃ u v : ℝ,u^2+v^2=1 ∧ u^2-v^2=x ∧ 2*u*v=y := by
    by_cases last : x= -1
    · subst x; have zero : y=0 := by nlinarith only [z,sq_nonneg y]
      exact ⟨0,1,by norm_num,by norm_num,by linarith only [zero]⟩
    have pos : 0<(1+x)/2 := by
      nlinarith only [z,sq_nonneg y,sq_nonneg (x+1),sq_pos_of_ne_zero (sub_ne_zero.mpr last)]
    let u := sqrt ((1+x)/2); have pu : 0<u := sqrt_pos.mpr pos
    have sq : u^2=(1+x)/2 := sq_sqrt pos.le
    have other : (y/(2*u))^2=(1-x)/2 := by
      field_simp [pu.ne']; linear_combination z+(2*x-2)*sq
    refine ⟨u,y/(2*u),by linarith only [sq,other],by linarith only [sq,other],?_⟩
    field_simp [pu.ne']
  have dsq : disc^2=(A-D)^2+(2*B)^2 := sq_sqrt (by positivity)
  have non : 0≤disc := sqrt_nonneg _
  let c := fun u v : ℝ => u^2-v^2; let s := fun u v : ℝ => 2*u*v
  have unit u v (z : u^2+v^2=(1:ℝ)) : (c u v)^2+(s u v)^2=1 := by
    dsimp only [c,s]; linear_combination (u^2+v^2+1)*z
  have form u v (z : u^2+v^2=(1:ℝ)) :
      2*cost u v=A+D+(A-D)*c (c u v) (s u v)+2*B*s (c u v) (s u v) := by
    have w := unit u v z; dsimp only [cost,cross,A,D,B,c,s] at w ⊢
    linear_combination (b^2+e^2+h^2+k^2)*w
  have lower x y (z : x^2+y^2=(1:ℝ)) : -disc≤(A-D)*x+2*B*y := by
    have v : ((A-D)*x+2*B*y)^2+((A-D)*y-2*B*x)^2=disc^2 := by
      linear_combination ((A-D)^2+(2*B)^2)*z-dsq
    nlinarith only [v,non,sq_nonneg ((A-D)*y-2*B*x),sq_nonneg ((A-D)*x+2*B*y+disc)]
  refine ⟨?_,?_,?_⟩
  · intro u v z; dsimp only [L]; have w := unit _ _ (unit u v z)
    linarith only [form u v z,lower _ _ w]
  · have axis : ∃ x y : ℝ,x^2+y^2=1 ∧ (A-D)*x+2*B*y= -disc := by
      by_cases z : disc=0
      · rw [z] at dsq; refine ⟨1,0,by norm_num,?_⟩; rw [z]; nlinarith only [dsq,sq_nonneg (2*B)]
      · refine ⟨-(A-D)/disc,-(2*B)/disc,?_,?_⟩ <;> field_simp [z] <;> nlinarith only [dsq]
    obtain ⟨x,y,xy,w⟩ := axis; obtain ⟨a,d,ad,hx,hy⟩ := circle x y xy
    obtain ⟨u,v,uv,ha,hd⟩ := circle a d ad; refine ⟨u,v,uv,?_⟩
    have eq := form u v uv; change c u v=a at ha; change s u v=d at hd
    change c a d=x at hx; change s a d=y at hy; rw [ha,hd,hx,hy] at eq
    dsimp only [L]; linarith only [w,eq]
  · have det : (A+D)^2-disc^2=4*(b*k-e*h)^2 := by
      rw [dsq]; dsimp only [A,B,D]; ring
    have tr : 0≤A+D := by dsimp only [A,D]; positivity
    have strict : disc<A+D := by
      by_contra! le
      nlinarith only [det,sq_pos_of_ne_zero (sub_ne_zero.mpr incompatible),
        mul_nonneg (sub_nonneg.mpr le) (add_nonneg non tr)]
    dsimp only [L]; linarith only [strict]

end MathlibExt.Probability
