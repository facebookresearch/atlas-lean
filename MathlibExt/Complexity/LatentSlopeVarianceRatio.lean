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
open Real Set

/-- **Slope identification and sensitivity to the error variance ratio of two readings.**
A latent signal of variance $w>0$ contributes with coefficients $1,t$ to two readings.
Their independent errors have positive variances $u,v$ and are uncorrelated with the
signal. Fix observed variances $A,B$ and covariance $C>0$, with $A>0$ and $C^2<AB$.
Without knowing $v/u$, the exact range of slopes is $(C/A,B/C)$. At ratio $h>0$
there is one slope: the positive root of $Ct^2+(hA-B)t-hC=0$. Increasing $h$ strictly
decreases the fitted slope; each feasible slope fixes all three variance components.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.33(a), p. 240, asks about vector-valued scores on product
inputs. The slope identification and variance-ratio sensitivity for two noisy readings are
proved here. -/
theorem latent_slope_variance_ratio (A B C : ℝ) (pa : 0 < A) (pc : 0 < C) (det : C ^ 2 < A * B) :
    let fit := fun t h : ℝ => ∃ w u v : ℝ,0<w ∧ 0<u ∧ 0<v ∧
      A=w+u ∧ B=t^2*w+v ∧ C=t*w ∧ v=h*u
    let ratio := fun t : ℝ => (B-C*t)/(A-C/t)
    let T := fun h : ℝ => (B-h*A+sqrt ((B-h*A)^2+4*h*C^2))/(2*C)
    (∀ t,(∃ h,fit t h) ↔ t∈Ioo (C/A) (B/C)) ∧ (∀ h>0,∀ t,fit t h ↔ t=T h) ∧
      StrictAntiOn T (Ioi 0) ∧ ∀ t∈Ioo (C/A) (B/C),fit t (ratio t) := by
  intro fit ratio T
  have l := div_pos pc pa
  have possible t (ht : t∈Ioo (C/A) (B/C)) : 0<ratio t ∧ fit t (ratio t) := by
    have pt := l.trans ht.1; have low := (div_lt_iff₀ pa).mp ht.1
    have hi := (lt_div_iff₀ pc).mp ht.2
    have pu : 0<A-C/t := sub_pos.mpr ((div_lt_iff₀ pt).mpr (by linarith only [low]))
    have pv : 0<B-C*t := by linarith only [hi]
    refine ⟨div_pos pv pu,C/t,A-C/t,B-C*t,div_pos pc pt,pu,pv,by ring,?_,?_,?_⟩
    · field_simp [pt.ne']; ring
    · field_simp [pt.ne']
    · exact (div_mul_cancel₀ _ pu.ne').symm
  have info t h (f : fit t h) : t∈Ioo (C/A) (B/C) ∧ ratio t=h := by
    obtain ⟨w,u,v,pw,pu,pv,a,b,c,eq⟩ := f
    have pt : 0<t := pos_of_mul_pos_left (c ▸ pc) pw.le
    have gain := mul_pos pt pu
    have lower := (div_lt_iff₀ pa).mpr (show C<t*A by nlinarith only [c,gain,congrArg (t*·) a])
    have upper := (lt_div_iff₀ pc).mpr (show t*C<B by nlinarith only [b,congrArg (t*·) c,pv])
    refine ⟨⟨lower,upper⟩,?_⟩
    have z : C/t=w := (div_eq_iff pt.ne').mpr (by linarith only [c])
    dsimp only [ratio]; rw [z,show A-w=u by linarith only [a]]; apply (div_eq_iff pu.ne').mpr
    nlinarith only [b,eq,congrArg (t*·) c]
  have anti : StrictAntiOn ratio (Ioo (C/A) (B/C)) := by
    intro x hx y hy xy; have px := l.trans hx.1; have py := l.trans hy.1
    have lower : 0<A-C/x :=
      sub_pos.mpr ((div_lt_iff₀ px).mpr (by linarith only [(div_lt_iff₀ pa).mp hx.1]))
    have upper : 0<B-C*y := by linarith only [(lt_div_iff₀ pc).mp hy.2]
    have den : A-C/x<A-C/y := sub_lt_sub_left (div_lt_div_of_pos_left pc px xy) _
    exact (div_lt_div_of_pos_left upper lower den).trans
      (div_lt_div_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_left xy pc) _) lower)
  have root h (ph : 0<h) : fit (T h) h := by
    let t := T h; let z := sqrt ((B-h*A)^2+4*h*C^2)
    have nz : 0<4*h*C^2 := by positivity
    have zz : z^2=(B-h*A)^2+4*h*C^2 := sq_sqrt (by positivity)
    have zp : 0≤z := sqrt_nonneg _
    have pt : 0<t := div_pos (by nlinarith only [zz,zp,nz]) (mul_pos two_pos pc)
    have defn : t*(2*C)=B-h*A+z := div_mul_cancel₀ _ (mul_pos two_pos pc).ne'
    have pol : C*t^2+(h*A-B)*t-h*C=0 := by
      apply mul_right_cancel₀ pc.ne'; nlinarith only [congrArg (fun x : ℝ => x^2)
        (show 2*C*t-(B-h*A)=z by linarith only [defn]),zz]
    have left : C/A<t := by
      by_contra! q; have q1 := (le_div_iff₀ pa).mp q
      have bt : 0<B-C*t := by
        apply sub_pos.mpr; apply (mul_lt_mul_iff_left₀ pa).mp
        nlinarith only [det,mul_le_mul_of_nonneg_left q1 pc.le]
      nlinarith only [pol,mul_nonpos_of_nonneg_of_nonpos ph.le (sub_nonpos.mpr q1),mul_pos pt bt]
    have right : t<B/C := by
      by_contra! q; have q1 := (div_le_iff₀ pc).mp q
      have gain := mul_pos ph (sub_pos.mpr ((div_lt_iff₀ pa).mp left))
      nlinarith only [pol,mul_nonneg pt.le (sub_nonneg.mpr q1),gain]
    have ht := (possible t ⟨left,right⟩).2
    have den : 0<A-C/t :=
      sub_pos.mpr ((div_lt_iff₀ pt).mpr (by linarith only [(div_lt_iff₀ pa).mp left]))
    have eq : ratio t=h := by
      apply (div_eq_iff den.ne').mpr; field_simp [pt.ne']; nlinarith only [pol]
    rw [eq] at ht; exact ht
  refine ⟨fun t => ⟨fun ⟨h,f⟩ => (info _ _ f).1,fun ht => ⟨_,(possible t ht).2⟩⟩,?_,?_,
    fun _ h => (possible _ h).2⟩
  · intro h ph t; have r := info _ _ (root h ph); exact ⟨fun f => anti.injOn (info _ _ f).1 r.1
      ((info _ _ f).2.trans r.2.symm),fun eq => eq ▸ root h ph⟩
  · intro a ha b hb lt; have u := info _ _ (root a ha); have v := info _ _ (root b hb)
    by_contra! le; have z := anti.antitoneOn u.1 v.1 le; rw [u.2,v.2] at z; exact lt.not_ge z

end MathlibExt.Probability
