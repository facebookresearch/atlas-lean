/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **The first two gap moments select the best discounted audit of competing clock scales.**
Two independent exponential timers have positive means $a,b$. For their unsigned finish-time
separation, let $m>0$ be the mean and $k>m^2$ half the second moment. The gap density mixes
exponentials of means $a,b$ with weights proportional to those means. Compare any two fits
to those moments whose sums of means differ. At scale $z>0$ the auditor averages the
exponential of minus the gap divided by $z$. The absolute difference between the two
predictions has a unique positive maximum. Its scale $u$ depends on the pilot moments
alone: $3u^2(u+m)^2=k(k-m^2)$. No mixture weights, rates, or labelled finish times need
be supplied to choose the audit. This compares distinct fits; it does not assert their existence.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.21, p. 334, considers exponential observations.
Proved here: the optimal discounted measurement for separating two moment-matched gap models.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unsigned_gap_discount_design (m k : ℝ) (mp : 0 < m) (scatter : m ^ 2 < k) :
    let fit := fun a b : ℝ => 0<a ∧ 0<b ∧ a^2+b^2=m*(a+b) ∧ a^3+b^3=k*(a+b)
    let L := fun a b z : ℝ => z*((a+b)*z+2*a*b)/((a+b)*(z+a)*(z+b))
    ∃ u>0,3*u^2*(u+m)^2=k*(k-m^2) ∧ ∀ a b c d,fit a b → fit c d → a+b≠c+d →
      ∀ z>0,|L a b z-L c d z|≤|L a b u-L c d u| ∧
        (|L a b z-L c d z|=|L a b u-L c d u| ↔ z=u) := by
  intro fit L; have kp : 0<k := (sq_nonneg m).trans_lt scatter
  let root := Real.sqrt (k*(k-m^2)/3); have rp : 0<root := Real.sqrt_pos.mpr (by positivity)
  have rr : root^2=k*(k-m^2)/3 := Real.sq_sqrt (by positivity)
  let u := (Real.sqrt (m^2+4*root)-m)/2
  have sq := Real.sq_sqrt (show 0≤m^2+4*root by positivity)
  have up : 0<u := by
    dsimp only [u]; by_contra! le
    have cmp := mul_self_le_mul_self (Real.sqrt_nonneg _) (show Real.sqrt
      (m^2+4*root)≤m by linarith)
    nlinarith only [cmp,sq,rp]
  have ur : u*(u+m)=root := by dsimp only [u]; nlinarith only [sq]
  have opt : 3*u^2*(u+m)^2=k*(k-m^2) := by rw [mul_assoc,←mul_pow,ur]; linarith only [rr]
  refine ⟨u,up,opt,?_⟩; intro a b c d ab cd ne
  let s := a+b; let t := c+d; let v := a*b; let w := c*d
  have stats x y (h : fit x y) : 2*(x*y)=(x+y)*((x+y)-m) ∧ 2*k=(x+y)*(3*m-(x+y)) := by
    obtain ⟨xp,yp,first,second⟩ := h; constructor
    · linear_combination -first
    · apply mul_left_cancel₀ (add_pos xp yp).ne'; linear_combination 3*(x+y)*first-2*second
  obtain ⟨vh,sh⟩ := stats a b ab; obtain ⟨wh,th⟩ := stats c d cd
  change 2*v=s*(s-m) at vh; change 2*w=t*(t-m) at wh
  change 2*k=s*(3*m-s) at sh; change 2*k=t*(3*m-t) at th
  have sums : s+t=3*m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne : s-t≠0); linear_combination sh-th
  have prod : s*t=2*k := by linear_combination s*sums-sh
  have middle : v+w+s*t=3*m^2 := by linear_combination (vh+wh+(s+t+2*m)*sums)/2
  have last : v*w=k*(k-m^2) := by
    calc
      v*w = (s*t)*((s*t)-m*(s+t)+m^2)/4 := by
        linear_combination w*vh/2+s*(s-m)*wh/4
      _ = _ := by rw [sums,prod]; ring
  let Q := fun z : ℝ => (z^2+s*z+v)*(z^2+t*z+w)
  have sp : 0<s := add_pos ab.1 ab.2.1; have tp : 0<t := add_pos cd.1 cd.2.1
  have vp : 0<v := mul_pos ab.1 ab.2.1; have wp : 0<w := mul_pos cd.1 cd.2.1
  have Qp z (zp : 0<z) : 0<Q z := by dsimp only [Q]; positivity
  let C := (s-m)*(t-m)*(t-s)/2
  have Cn : C≠0 := by
    have sm : 0<s-m := pos_of_mul_pos_right (by linarith only [vh,vp] : 0<s*(s-m)) sp.le
    have tm : 0<t-m := pos_of_mul_pos_right (by linarith only [wh,wp] : 0<t*(t-m)) tp.le
    exact div_ne_zero (mul_ne_zero (mul_pos sm tm).ne' (sub_ne_zero.mpr ne.symm)) (by norm_num)
  have formula x y z (h : fit x y) (zp : 0<z) :
      L x y z=z*(z+x+y-m)/(z^2+(x+y)*z+x*y) := by
    have pair := (stats x y h).1; obtain ⟨xp,yp,_⟩ := h; dsimp only [L]
    have eq1 : (x+y)*z+2*x*y=(x+y)*(z+x+y-m) := by linear_combination pair
    have eq2 : z^2+(x+y)*z+x*y=(z+x)*(z+y) := by ring
    rw [eq1,eq2]; field_simp
  have response z (zp : 0<z) : |L a b z-L c d z|=|C| *z/Q z := by
    have e : L a b z-L c d z=C*z/Q z := by
      have nr : (z+s-m)*(z^2+t*z+w)-(z+t-m)*(z^2+s*z+v)=C := by
        dsimp only [C]; linear_combination ((z+s-m)*wh-(z+t-m)*vh+z*(t-s)*sums)/2
      have s1 : z+a+b-m=z+s-m := by dsimp only [s]; ring
      have t1 : z+c+d-m=z+t-m := by dsimp only [t]; ring
      rw [formula a b z ab zp,formula c d z cd zp,s1,t1]
      change z*(z+s-m)/(z^2+s*z+v)-z*(z+t-m)/(z^2+t*z+w)=C*z/((z^2+s*z+v)*(z^2+t*z+w))
      rw [div_sub_div _ _ (by positivity : z^2+s*z+v≠0) (by positivity : z^2+t*z+w≠0)]
      congr 1; linear_combination z*nr
    rw [e,abs_div,abs_mul,abs_of_pos zp,abs_of_pos (Qp _ zp)]
  intro z zp; rw [response z zp,response u up]; by_cases same : z=u
  · subst z; simp
  have pos : 0<u*(z-u)^2*(z^2+2*u*z+3*u^2+3*m*(z+2*u)+3*m^2) := by
    exact mul_pos (mul_pos up (sq_pos_of_ne_zero (sub_ne_zero.mpr same))) (by positivity)
  have cert : u*Q z-z*Q u=u*(z-u)^2*(z^2+2*u*z+3*u^2+3*m*(z+2*u)+3*m^2) := by
    dsimp only [Q]; linear_combination u*z*(z^2-u^2)*sums+u*z*(z-u)*middle+(u-z)*(last-opt)
  have lt : (|C| * z)/Q z < (|C| * u)/Q u := by
    apply (div_lt_div_iff₀ (Qp _ zp) (Qp _ up)).mpr
    nlinarith only [mul_pos (abs_pos.mpr Cn) (show 0<u*Q z-z*Q u by linarith only [cert,pos])]
  exact ⟨lt.le,iff_of_false lt.ne same⟩

end InformationTheory
