/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **The singleton law uniquely minimizes two-exposure conditional parity calibration area.**
Thin batches of one to three items independently, discarding empty retained batches. Read the
fraction of odd retained counts at two exposures $0<x<y\le1$. Let $u,v,w$ be the normalized
size-biased masses at one, two and three. Write $b=v/2+w$, $c=w/3$. The reading is
$R(t)=(1-2bt+4ct^2)/(1-bt+ct^2)$. Its cleared equation for $b,c$ has coefficients
$t(2-R(t))$ and $t^2(R(t)-4)$. The absolute determinant of the two equations has attained
minimum $3xy(y-x)$ over the batch laws, achieved only if every batch is a singleton.
No readout of the discarded fraction is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, considers repeated binary observations.
Proved here: the unique worst batch law for the specified conditional parity equations.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_parity_exposure_volume (x y : ℝ) (xp : 0 < x) (xy : x < y) (yu : y ≤ 1) :
    let R := fun b c t : ℝ => (1-2*b*t+4*c*t^2)/(1-b*t+c*t^2)
    let V := fun b c => |x*(2-R b c x)*y^2*(R b c y-4)-y*(2-R b c y)*x^2*(R b c x-4)|
    let L := 3*x*y*(y-x)
    ∀ u v w : ℝ,0≤u → 0≤v → 0≤w → u+v+w=1 →
      L≤V (v/2+w) (w/3) ∧ (V (v/2+w) (w/3)=L ↔ u=1) := by
  intro R V L u v w un vn wn sum; have yp := xp.trans xy; have xu := xy.le.trans yu
  have lp : 0<L := mul_pos (mul_pos (mul_pos (by norm_num) xp) yp) (sub_pos.mpr xy)
  by_cases one : u=1
  · have vz : v=0 := by linarith only [sum,one,wn,vn]
    have wz : w=0 := by linarith only [sum,one,wn,vn]
    have e : V (v/2+w) (w/3)=L := by
      rw [vz,wz]; norm_num [V,R]; rw [abs_of_nonpos (by dsimp only [L] at lp; linarith only [lp])]
      dsimp only [L]; ring
    simp [e,one]
  · let b := v/2+w; let c := w/3
    let D := fun t => 1-b*t+c*t^2; let J := fun t : ℝ => 1-t/2; let K := fun t : ℝ => 1-t+t^2/3
    have split t : D t=u+v*J t+w*K t := by dsimp only [D,J,K,b,c]; linear_combination -sum
    have jk t (tn : 0≤t) (tu : t≤1) : 0<K t ∧ K t≤J t ∧ J t≤1 := by
      dsimp only [K,J]; refine ⟨by nlinarith only [sq_nonneg (t-1),tu],?_,by linarith⟩
      nlinarith only [mul_nonneg tn (sub_nonneg.mpr tu),tn]
    have dx t (tn : 0≤t) (tu : t≤1) : 0<D t := by
      rw [split]; obtain ⟨pos,le,hi⟩ := jk t tn tu
      have h : (u+v+w)*K t≤u+v*J t+w*K t := by
        nlinarith only [mul_nonneg un (sub_nonneg.mpr (le.trans hi)),
          mul_nonneg vn (sub_nonneg.mpr le)]
      rw [sum,one_mul] at h; exact pos.trans_le h
    have cov : D x*D y≤u+v*J x*J y+w*K x*K y := by
      rw [split,split]; have jx := jk x xp.le xu; have jy := jk y yp.le yu
      have covId : (u+v+w)*(u+v*J x*J y+w*K x*K y)-(u+v*J x+w*K x)*(u+v*J y+w*K y)=
          u*v*(1-J x)*(1-J y)+u*w*(1-K x)*(1-K y)+v*w*(J x-K x)*(J y-K y) := by ring
      rw [sum,one_mul] at covId
      have a := sub_nonneg.mpr jx.2.2; have d := sub_nonneg.mpr jy.2.2
      have e := sub_nonneg.mpr (jx.2.1.trans jx.2.2); have f := sub_nonneg.mpr (jy.2.1.trans jy.2.2)
      have g := sub_nonneg.mpr jx.2.1; have h := sub_nonneg.mpr jy.2.1
      have good : 0≤u*v*(1-J x)*(1-J y)+u*w*(1-K x)*(1-K y)+v*w*(J x-K x)*(J y-K y) := by positivity
      linarith only [covId,good]
    have jbound : 3*J x*J y<3-x-y := by
      dsimp only [J]; nlinarith only [mul_nonneg xp.le (sub_nonneg.mpr yu),
        mul_nonneg yp.le (sub_nonneg.mpr xu),mul_pos xp yp]
    let l := fun t : ℝ => (1-t)^2; let m := fun t : ℝ => 2*t*(1-t); let r := fun t : ℝ => t^2
    have hx := sub_nonneg.mpr xu; have hy := sub_nonneg.mpr yu
    have kb : 3-2*(x+y)+2*x*y-3*K x*K y=
        (l x*m y+m x*l y+m x*r y+r x*m y)/2+3*m x*m y/4+2*r x*r y/3 := by dsimp [l,m,r,K]; ring
    have pos : 0<3-2*(x+y)+2*x*y-3*K x*K y := by rw [kb]; dsimp only [l,m,r]; positivity
    have bound : 3*D x*D y<3-2*b*(x+y)+6*c*x*y := by
      dsimp only [b,c]; rcases vn.eq_or_lt with vz|vg
      · have wg : 0<w := by by_contra! z; apply one; linarith only [sum,vz,z,wn]
        nlinarith only [cov,mul_nonneg vn (sub_nonneg.mpr jbound.le),sum,mul_pos wg pos]
      · nlinarith only [cov,mul_pos vg (sub_pos.mpr jbound),mul_nonneg wn pos.le,sum]
    have frac (z : ℝ) (zn : 0≤z) (zu : z≤1) : R b c z*D z=1-2*b*z+4*c*z^2 :=
      div_mul_cancel₀ _ (dx z zn zu).ne'
    have lhs (z : ℝ) (zn : 0≤z) (zu : z≤1) : (2-R b c z)*D z=1-2*c*z^2 := by
      have e := frac z zn zu; dsimp only [D] at e ⊢; linear_combination -e
    have rhs (z : ℝ) (zn : 0≤z) (zu : z≤1) : (R b c z-4)*D z=2*b*z-3 := by
      have e := frac z zn zu; dsimp only [D] at e ⊢; linear_combination e
    have vol : (x*(2-R b c x)*y^2*(R b c y-4)-y*(2-R b c y)*x^2*(R b c x-4))*(D x*D y)=
        -(x*y*(y-x))*(3-2*b*(x+y)+6*c*x*y) := by
      calc _ = x*y*(y*((2-R b c x)*D x)*((R b c y-4)*D y)-
          x*((2-R b c y)*D y)*((R b c x-4)*D x)) := by ring
           _ = _ := by rw [lhs x xp.le xu,lhs y yp.le yu,rhs x xp.le xu,rhs y yp.le yu]; ring
    have better : L<V b c := by
      change L < |_|; apply lt_of_lt_of_le _ (neg_le_abs _)
      apply (mul_lt_mul_iff_of_pos_right (mul_pos (dx _ xp.le xu) (dx _ yp.le yu))).mp
      have delta := mul_pos (mul_pos (mul_pos xp yp) (sub_pos.mpr xy)) (sub_pos.mpr bound)
      dsimp only [L]; nlinarith only [vol,delta]
    exact ⟨better.le,iff_of_false better.ne' one⟩

end InformationTheory
