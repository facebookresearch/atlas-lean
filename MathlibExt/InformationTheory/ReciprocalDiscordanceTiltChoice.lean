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
open Set

/-- **The better direction of an odds stress test becomes strictly more favorable with dose.**
Two pairs of independent bits have equal discordance at baseline. In each pair let $P$ be
the product of its positive odds, and write $u=(P-1)/(P+1)$. The common baseline fixes
$m>0$, the odds sum divided by $1+P$. After multiplying all odds by $t$, discordance is
$F(t,u)=2mt/[1-u+2mt+(1+u)t^2]$. Let $u<v$ denote the pair shapes. For $t>1$ compare the
absolute between-pair gap at $t$ to that at $1/t$. Their ratio strictly decreases with $t$
if $u+v>0$, strictly increases if $u+v<0$, and is always one if $u+v=0$. The comparison is
of relative discrimination, not the absolute power of ever stronger doses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, poses repeated binary observations.
Proved here: the direction and strict dose ordering for baseline-matched discordance gaps.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reciprocal_discordance_tilt_choice (m u v : ℝ) (mp : 0 < m) (ul : -1 < u)
    (uv : u < v) (vu : v < 1) :
    let F := fun t b : ℝ => 2*m*t/(1-b+2*m*t+(1+b)*t^2)
    let R := fun t : ℝ => |F t u-F t v| / |F (1/t) u-F (1/t) v|
    (0<u+v → StrictAntiOn R (Ioi 1)) ∧ (u+v<0 → StrictMonoOn R (Ioi 1)) ∧
      (u+v=0 → ∀ t>1,R t=1) := by
  intro F R
  let W := fun t : ℝ => 1+2*m*t+t^2
  let z := fun t : ℝ => (t^2-1)/W t
  let K := fun b t : ℝ => 1-b+2*m*t+(1+b)*t^2
  have wp t (tp : 0<t) : 0<W t := by dsimp only [W]; positivity
  have zi t (ht : 1<t) : z t∈Ioo (0:ℝ) 1 := by
    have tp := zero_lt_one.trans ht
    refine ⟨div_pos (by nlinarith only [ht,sq_nonneg (t-1)]) (wp _ tp),?_⟩
    apply (div_lt_one (wp _ tp)).mpr; dsimp only [W]; nlinarith only [mul_pos mp tp]
  have mon : StrictMonoOn z (Ioi 1) := by
    intro x hx y hy xy; have xp := zero_lt_one.trans hx; have yp := zero_lt_one.trans hy
    apply (div_lt_div_iff₀ (wp _ xp) (wp _ yp)).mpr; dsimp only [W]
    nlinarith only [mul_pos (sub_pos.mpr xy) (show 0<2*(x+y+m*(x*y+1)) by positivity)]
  let N := fun x : ℝ => (1-u*x)*(1-v*x)
  let D := fun x : ℝ => (1+u*x)*(1+v*x)
  have fac b (lo : -1<b) (hi : b<1) x (h : x∈Ioo (0:ℝ) 1) : 0<1+b*x ∧ 0<1-b*x := by
    constructor <;> nlinarith only [mul_pos (by linarith only [lo] : 0<b+1) h.1,
      mul_pos (sub_pos.mpr hi) h.1,h.2]
  have form t (ht : 1<t) : R t=N (z t)/D (z t) := by
    have tp := zero_lt_one.trans ht; have zp := zi t ht
    have f b (lo : -1<b) (hi : b<1) :
        F t b=2*m*t/(W t*(1+b*z t)) ∧ F (1/t) b=2*m*t/(W t*(1-b*z t)) := by
      have w := (wp _ tp).ne'; have dz := fac b lo hi _ zp
      have e : W t*(1+b*z t)=K b t := by dsimp only [z,K,W] at *; field_simp; ring
      have j : W t*(1-b*z t)=t^2*K b (1/t) := by dsimp only [z,K,W] at *; field_simp; ring
      rw [e,j]; refine ⟨rfl,?_⟩; change 2*m*(1/t)/K b (1/t)=_; field_simp
    have fu := f u ul (uv.trans vu); have fv := f v (ul.trans uv) vu
    have hu := fac u ul (uv.trans vu) _ zp; have hv := fac v (ul.trans uv) vu _ zp
    have pos := wp _ tp
    have e : F t u-F t v=2*m*t*(v-u)*z t/(W t*D (z t)) := by
      rw [fu.1,fv.1]; dsimp only [D]
      rw [div_sub_div _ _ (mul_pos pos hu.1).ne' (mul_pos pos hv.1).ne']
      apply (div_eq_div_iff ((mul_pos (mul_pos pos hu.1) (mul_pos pos hv.1)).ne')
        (mul_pos pos (mul_pos hu.1 hv.1)).ne').mpr; ring
    have j : F (1/t) v-F (1/t) u=2*m*t*(v-u)*z t/(W t*N (z t)) := by
      rw [fu.2,fv.2]; dsimp only [N]
      rw [div_sub_div _ _ (mul_pos pos hv.2).ne' (mul_pos pos hu.2).ne']
      apply (div_eq_div_iff ((mul_pos (mul_pos pos hv.2) (mul_pos pos hu.2)).ne')
        (mul_pos pos (mul_pos hu.2 hv.2)).ne').mpr; ring
    have k : 0<2*m*t*(v-u)*z t := by have l := sub_pos.mpr uv; have h := zp.1; positivity
    have n : 0<N (z t) := mul_pos hu.2 hv.2; have d : 0<D (z t) := mul_pos hu.1 hv.1
    dsimp only [R]; rw [abs_sub_comm (F (1/t) u),e,j,abs_of_pos (div_pos k (mul_pos pos d)),
      abs_of_pos (div_pos k (mul_pos pos n))]; field_simp [zp.1.ne']
  have delta x y (hx : 1<x) (hy : 1<y) (xy : x<y) :
      R x-R y=(2*(u+v)*(z y-z x)*(1-(u*z x)*(v*z y)))/(D (z x)*D (z y)) := by
    have dp t (ht : 1<t) : 0<D (z t) := mul_pos (fac u ul (uv.trans vu) _ (zi t ht)).1
      (fac v (ul.trans uv) vu _ (zi t ht)).1
    rw [form x hx,form y hy]; field_simp [(dp x hx).ne',(dp y hy).ne']; dsimp only [D,N]; ring
  have positive x y (hx : 1<x) (hy : 1<y) : 0<1-(u*z x)*(v*z y) := by
    have a := fac u ul (uv.trans vu) _ (zi x hx); have b := fac v (ul.trans uv) vu _ (zi y hy)
    have ab := mul_pos a.1 b.2; have ba := mul_pos a.2 b.1; nlinarith only [ab,ba]
  have dp t (ht : 1<t) : 0<D (z t) := mul_pos (fac u ul (uv.trans vu) _ (zi t ht)).1
    (fac v (ul.trans uv) vu _ (zi t ht)).1
  refine ⟨?_,?_,?_⟩
  · intro h x hx y hy xy; apply sub_pos.mp; rw [delta _ _ hx hy xy]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) h) (sub_pos.mpr (mon hx hy xy)))
      (positive _ _ hx hy)) (mul_pos (dp _ hx) (dp _ hy))
  · intro h x hx y hy xy; apply sub_neg.mp; rw [delta _ _ hx hy xy]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) h) (sub_pos.mpr (mon hx hy xy))) (positive _ _ hx hy))
      (mul_pos (dp _ hx) (dp _ hy))
  · intro h t ht; rw [form t ht,div_eq_one_iff_eq (dp _ ht).ne']; dsimp only [N,D]
    linear_combination -2*z t*h

end InformationTheory
