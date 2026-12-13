/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two imperfect joint-completion frequencies give a sharp third-reading interval.**
Two independent clocks have distinct one-step failure probabilities strictly between
zero and one. Even after both have finished, a common efficiency strictly below one
scales the reported completion frequency. Fix the first frequency $a$ and the second
at $a(1+k)$. The compatible third frequencies form an open interval. Each interior
reading identifies both clock factors in order and the reporting efficiency.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent product samples. The range
and inverse for censored joint completions are proved here. -/
theorem censored_joint_completion_range (a k : ℝ) (pa : 0 < a) (pk : 0 < k) (cap : k < 3) :
    let F := fun (x y g : ℝ) (n : ℕ) => g*(1-x^n)*(1-y^n)
    let fit := fun x y g => x∈Ioo (0:ℝ) y ∧ y<1 ∧ g∈Ioo (0:ℝ) 1 ∧ F x y g 1=a ∧ F x y g 2=a*(1+k)
    let l := max 0 ((a+k-1)/2); let u := (sqrt (1+k)-1)^2
    let H := fun p : ℝ => a*(1+k+k^2-(2+k)*p+p^2)
    l<u → ∀ v : ℝ,let good := fun (r : ℝ × ℝ × ℝ) => fit r.1 r.2.1 r.2.2 ∧ F r.1 r.2.1 r.2.2 3=v
      ((∃ r,good r) ↔ H u<v ∧ v<H l) ∧ (H u<v ∧ v<H l → ∃! r,good r) := by
  intro F fit l u H room v good
  let z := sqrt (1+k); have pz : 0<z := sqrt_pos.mpr (by positivity)
  have zz : z^2=1+k := sq_sqrt (by positivity)
  have z1 : 1<z := by nlinarith only [zz,pk,pz]
  have z2 : z<2 := by nlinarith only [zz,cap,pz]
  have ul : 0<u := sq_pos_of_pos (sub_pos.mpr z1)
  have us : u<1 := by dsimp only [u]; change (z-1)^2<1; nlinarith only [mul_pos (sub_pos.mpr z2) pz]
  have uk : u<k := by change (z-1)^2<k; nlinarith only [zz,z1]
  have nn : 0≤l := le_max_left _ _
  have mono : StrictAntiOn H (Icc l u) := by
    intro x hx y hy xy; dsimp only [H]
    have e : 0<2+k-x-y := by linarith only [hx.2,hy.2,us,pk]
    nlinarith only [mul_pos pa (mul_pos (sub_pos.mpr xy) e)]
  have e2 x y g : F x y g 2=F x y g 1*(1+x)*(1+y) := by dsimp only [F]; ring
  have e3 x y g : F x y g 3=F x y g 1*(1+x+x^2)*(1+y+y^2) := by dsimp only [F]; ring
  have val x y g (h : F x y g 1=a) (rel : x+y+x*y=k) : F x y g 3=H (x*y) := by
    rw [e3,h]; dsimp only [H]; rw [←rel]; ring
  have disc p : (k-p)^2-4*p=(u-p)*((z+1)^2-p) := by
    dsimp only [u]; change (k-p)^2-4*p=((z-1)^2-p)*_; linear_combination -(k+z^2-1-2*p)*zz
  have read x y g (fitxy : fit x y g) : x*y∈Ioo l u ∧ x+y=k-x*y ∧
      g=a/(1-k+2*(x*y)) ∧ F x y g 3=H (x*y) := by
    obtain ⟨⟨px,xy⟩,ys,⟨pg,gs⟩,f1,f2⟩ := fitxy
    rw [e2,f1] at f2
    have zEq : a*((1+x)*(1+y))=a*(1+k) := by linear_combination f2
    have rel : x+y+x*y=k := by nlinarith only [mul_left_cancel₀ pa.ne' zEq]
    let p := x*y; have pos : 0<p := mul_pos px (px.trans xy); have small : p<1 := by
      nlinarith only [mul_lt_mul_of_pos_left ys px,xy,ys]
    have surv : (1-x)*(1-y)=1-k+2*p := by dsimp only [p]; linear_combination -rel
    have aobs : g*((1-x)*(1-y))=a := by
      dsimp only [F] at f1; simpa only [pow_one,mul_assoc] using f1
    have posProd := mul_pos (sub_pos.mpr (xy.trans ys)) (sub_pos.mpr ys)
    have lower : l<p := by
      apply max_lt pos; linarith only [mul_lt_mul_of_pos_right gs posProd,surv,aobs]
    have dq : 0<(k-p)^2-4*p := by
      dsimp only [p]; rw [←rel]; nlinarith only [sq_pos_of_pos (sub_pos.mpr xy)]
    have far : 0<(z+1)^2-p := by nlinarith only [small,z1,sq_nonneg z]
    rw [disc] at dq; have high : p<u := sub_pos.mp (pos_of_mul_pos_left dq far.le)
    refine ⟨⟨lower,high⟩,by linarith only [rel],?_,val _ _ _ f1 rel⟩
    apply (eq_div_iff (show 1-k+2*(x*y)≠0 by rw [←surv]; exact posProd.ne')).mpr
    rw [←surv]; exact aobs
  have nec : (∃ r,good r) → H u<v ∧ v<H l := by
    rintro ⟨⟨x,y,g⟩,fitxy,rfl⟩; obtain ⟨h,_,_,eq⟩ := read x y g fitxy; rw [eq]
    exact ⟨mono ⟨h.1.le,h.2.le⟩ ⟨room.le,le_rfl⟩ h.2,mono ⟨le_rfl,room.le⟩ ⟨h.1.le,h.2.le⟩ h.1⟩
  suffices enough : H u<v ∧ v<H l → ∃! r,good r from ⟨⟨nec,fun h => (enough h).exists⟩,enough⟩
  rintro ⟨lo,hi⟩; obtain ⟨p,pb,eq⟩ := intermediate_value_Icc' room.le
    (by dsimp only [H]; fun_prop : ContinuousOn H (Icc l u))
    (show v∈Icc (H u) (H l) from ⟨lo.le,hi.le⟩)
  have pl : l<p := lt_of_le_of_ne pb.1 (by rintro rfl; linarith only [hi,eq])
  have pu : p<u := lt_of_le_of_ne pb.2 (by rintro rfl; linarith only [lo,eq])
  have pp := nn.trans_lt pl; have dk := pu.trans uk
  have surv : a<1-k+2*p := by linarith only [le_max_right (0:ℝ) ((a+k-1)/2),pl]
  have good : 0<(k-p)^2-4*p := by
    rw [disc]; exact mul_pos (sub_pos.mpr pu) (by nlinarith only [pu,us,z1,sq_nonneg z])
  let d := sqrt ((k-p)^2-4*p); let x := (k-p-d)/2; let y := (k-p+d)/2
  have sd : d^2=(k-p)^2-4*p := sq_sqrt good.le; have pd : 0<d := sqrt_pos.mpr good
  have sum : x+y=k-p := by dsimp only [x,y]; ring
  have prod : x*y=p := by dsimp only [x,y]; linear_combination -sd/4
  have xy : x<y := by dsimp only [x,y]; linarith only [pd]
  have px : 0<x := by
    by_contra! no; have y0 : 0<y := by linarith only [sum,dk,no]
    exact pp.not_ge (prod ▸ mul_nonpos_of_nonpos_of_nonneg no y0.le)
  have sy : y<1 := by
    by_contra! no; have sx : x<1 := by
      by_contra! h; have non := mul_le_mul_of_nonneg_left no (zero_le_one.trans h)
      nlinarith only [prod,pu,us,non,h]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr sx.le) (sub_nonpos.mpr no),
      sum,prod,surv,pa]
  let g := a/(1-k+2*p); have den := pa.trans surv
  have f1 : F x y g 1=a := by
    dsimp only [F]
    rw [pow_one,pow_one,mul_assoc,show (1-x)*(1-y)=1-k+2*p by linarith only [sum,prod]]
    exact div_mul_cancel₀ _ den.ne'
  have rel : x+y+x*y=k := by linarith only [sum,prod]
  refine ⟨(x,y,g),⟨⟨⟨px,xy⟩,sy,⟨div_pos pa den,(div_lt_one den).mpr surv⟩,f1,?_⟩,?_⟩,?_⟩
  · rw [e2,f1]; linear_combination a*rel
  · rw [val _ _ _ f1 rel,prod,eq]
  · rintro ⟨X,Y,G⟩ ⟨hh,E⟩; obtain ⟨order,s1,rate,e3⟩ := read X Y G hh
    have same : X*Y=p := mono.injOn ⟨order.1.le,order.2.le⟩ pb (e3.symm.trans (E.trans eq.symm))
    rw [same] at s1 rate; have roots : (X-x)*(X-y)=0 := by
      linear_combination X*(s1-sum)-same+prod
    rcases mul_eq_zero.mp roots with a0|b0
    · have x0 := sub_eq_zero.mp a0
      exact Prod.ext x0 (Prod.ext (by linarith only [x0,s1,sum]) rate)
    · have y0 := sub_eq_zero.mp b0; have ord := hh.1.2
      exfalso; linarith only [y0,s1,sum,xy,ord]

end MathlibExt.Probability
