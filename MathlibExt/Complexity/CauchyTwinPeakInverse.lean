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

/-- **Peak spacing and contrast identify a bimodal equal-weight Cauchy mixture.**
The two centers are $-a,a$ with $a>0$ and common scale $b>0$. When $3a^2>b^2$, the mixture has
exactly two global maxima. Their squared distance from the center and their height
divided by the central height recover both $a$ and $b$. In particular, the height is
that of the mixture, not a likelihood ratio between its two components.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, describes the rotation symmetry of standard
Gaussian coordinates. Their coordinate ratio gives the Cauchy family; the peak calibration of a
mixture of two shifted laws is proved here. -/
theorem cauchy_twin_peak_inverse (a b : ℝ) (pa : 0 < a) (pb : 0 < b) (split : b ^ 2 < 3 * a ^ 2) :
    let B := a^2+b^2; let z := sqrt B; let u := a/z; let y := B*(2*u-1); let x := sqrt y
    let F := fun t : ℝ => (1/((t-a)^2+b^2)+1/((t+a)^2+b^2))/2
    let R := F x/F 0; let v := (1+sqrt (1-1/R))/2
    0<x ∧ (∀ t,F t≤F x ∧ (F t=F x ↔ t=x ∨ t= -x)) ∧ 1<R ∧ v=u ∧
      v*sqrt (y/(2*v-1))=a ∧ sqrt ((1-v^2)*(y/(2*v-1)))=b := by
  intro B z u y x F R v; have pos : 0<B := add_pos (sq_pos_of_pos pa) (sq_pos_of_pos pb)
  have pz : 0<z := sqrt_pos.mpr pos; have zz : z^2=B := sq_sqrt pos.le
  have az : a<z := by dsimp only [B] at zz; nlinarith only [zz,sq_pos_of_pos pb,pa,pz]
  have za : z<2*a := by
    dsimp only [B] at zz; by_contra! no
    nlinarith only [zz,split,mul_nonneg (sub_nonneg.mpr no) (show 0≤z+2*a by positivity)]
  have unit : u<1 := (div_lt_one pz).mpr az
  have hi : 0<2*u-1 := by
    dsimp only [u]; have h : 1/2<a/z := (lt_div_iff₀ pz).mpr (by linarith); linarith
  have py : 0<y := mul_pos pos hi; have xx : x^2=y := sq_sqrt py.le
  have uz : u*z=a := div_mul_cancel₀ _ pz.ne'
  let den := fun t : ℝ => ((t-a)^2+b^2)*((t+a)^2+b^2)
  have l t : 0<(t-a)^2+b^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos pb)
  have r t : 0<(t+a)^2+b^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos pb)
  have pd t : 0<den t := mul_pos (l t) (r t)
  have form t : F t=(B+t^2)/den t := by dsimp only [F,B,den]; field_simp [(l t).ne',(r t).ne']; ring
  let D := 4*a*(z-a); have pD : 0<D := mul_pos (by positivity) (sub_pos.mpr az)
  have key t : den t-D*(B+t^2)=(t^2-y)^2 := by
    have eqy : y=2*a*z-B := by dsimp only [y]; linear_combination 2*z*uz-2*u*zz
    rw [eqy]; dsimp only [den,D,B]; dsimp only [B] at zz; linear_combination -4*a^2*zz
  have eqx : F x=1/D := by
    rw [form,div_eq_div_iff (pd x).ne' pD.ne']
    nlinarith only [key x,xx,congrArg (fun t : ℝ => t^2) (sub_eq_zero.mpr xx)]
  have base : F 0=1/B := by dsimp only [F,B]; norm_num
  have ratio : R=1/(4*u*(1-u)) := by
    dsimp only [R]; rw [eqx,base]; dsimp only [D,u]
    field_simp [pz.ne',pos.ne',pa.ne',(sub_pos.mpr az).ne']; nlinarith only [zz]
  have low : 1<R := by
    rw [ratio,one_lt_div (mul_pos (mul_pos (by norm_num) (div_pos pa pz)) (sub_pos.mpr unit))]
    nlinarith only [sq_pos_of_pos hi]
  have v0 : v=u := by
    dsimp only [v]; rw [ratio]; have eq : 1-1/(1/(4*u*(1-u)))=(2*u-1)^2 := by simp; ring
    rw [eq,sqrt_sq hi.le]; ring
  refine ⟨sqrt_pos.mpr py,?_,low,v0,?_,?_⟩
  · intro t; rw [eqx,form,div_le_div_iff₀ (pd t) pD,div_eq_div_iff (pd t).ne' pD.ne']
    refine ⟨by nlinarith only [key t,sq_nonneg (t^2-y)],?_⟩
    rw [←sq_eq_sq_iff_eq_or_eq_neg,xx]; constructor
    · intro eq; have sq : (t^2-y)^2=0 := by linarith only [eq,key t]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq)
    · intro eq; have h := key t; rw [eq,sub_self,zero_pow (by decide)] at h
      rw [eq]; linarith only [h]
  · rw [v0,show y/(2*u-1)=B from mul_div_cancel_right₀ _ hi.ne']; exact uz
  · rw [v0,show y/(2*u-1)=B from mul_div_cancel_right₀ _ hi.ne']; have id : (1-u^2)*B=b^2 := by
      rw [←zz]; dsimp only [B] at zz; nlinarith only [zz,congrArg (fun e : ℝ => e^2) uz]
    rw [id,sqrt_sq pb.le]

end MathlibExt.Probability
