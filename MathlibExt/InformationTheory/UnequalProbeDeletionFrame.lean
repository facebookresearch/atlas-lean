/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Unequal planar probes must equalize all three single-deletion precision bounds.**
Three unit sensing directions have squared gains $a<b<c$. An adversary drops one reading.
Write $u,v,w$ for the inner products of direction pairs $12,23,31$. Their unit-diagonal Gram
matrix is planar precisely when it is positive semidefinite and its determinant is zero. At
a proposed precision floor $0\le t\le a$, put $X=1-t/a,Y=1-t/b,Z=1-t/c$. The three bounds
$u^2\le XY,v^2\le YZ,w^2\le ZX$ say that each surviving two-probe information matrix has
both eigenvalues at least $t$. The best floor is interior and satisfies
$XY+YZ+ZX+2XYZ=1$. At that floor all three bounds are equalities and the product of the
three correlations is negative. Conversely those magnitudes and that sign describe every
optimal Gram triple.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses a problem about a fixed regression design.
Proved here: the deletion floor and equality classification for three differently weighted probes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unequal_probe_deletion_frame (a b c : ℝ) (ap : 0 < a) (ab : a < b) (bc : b < c) :
    let X := fun d t : ℝ => 1-t/d
    let P := fun t : ℝ => let x := X a t; let y := X b t; let z := X c t
      x*y+y*z+z*x+2*x*y*z
    let fits := fun t u v w : ℝ => 1+2*u*v*w=u^2+v^2+w^2 ∧
      u^2≤X a t*X b t ∧ v^2≤X b t*X c t ∧ w^2≤X c t*X a t
    ∃ t∈Ioo (0:ℝ) a,P t=1 ∧ IsGreatest {s∈Icc (0:ℝ) a | ∃ u v w,fits s u v w} t ∧
      ∀ u v w,fits t u v w ↔ u^2=X a t*X b t ∧ v^2=X b t*X c t ∧
        w^2=X c t*X a t ∧ u*v*w<0 := by
  intro X P fits; have bp := ap.trans ab; have cp := bp.trans bc
  have nn d (ad : a≤d) (dp : 0<d) s (hi : s≤a) : 0≤X d s :=
    sub_nonneg.mpr ((div_le_one dp).mpr (hi.trans ad))
  have mono d (dp : 0<d) s t (lt : s<t) : X d t<X d s := by
    dsimp only [X]; linarith only [div_lt_div_of_pos_right lt dp]
  have endpoints : P 0>1 ∧ P a<1 := by
    constructor
    · norm_num [P,X]
    · have ya := nn b ab.le bp a le_rfl; have za := nn c (ab.trans bc).le cp a le_rfl
      have y : X b a<1 := by dsimp only [X]; linarith only [div_pos ap bp]
      have z : X c a<1 := by dsimp only [X]; linarith only [div_pos ap cp]
      have eq : X a a=0 := by dsimp only [X]; rw [div_self ap.ne',sub_self]
      dsimp only [P]; rw [eq]; nlinarith only [mul_pos (sub_pos.mpr y) (sub_pos.mpr z),
        mul_nonneg ya (sub_nonneg.mpr z.le),y,z]
  have cont : Continuous P := by dsimp only [P,X]; fun_prop
  obtain ⟨t,⟨lo,hi⟩,root⟩ := intermediate_value_Icc' ap.le cont.continuousOn
    ⟨endpoints.2.le,endpoints.1.le⟩
  have tl : 0<t := lt_of_le_of_ne lo (by rintro rfl; exact endpoints.1.ne' root)
  have th : t<a := lt_of_le_of_ne hi (by rintro rfl; exact endpoints.2.ne root)
  let x := X a t; let y := X b t; let z := X c t
  have xp : 0<x := sub_pos.mpr ((div_lt_one ap).mpr th)
  have yp : 0<y := sub_pos.mpr ((div_lt_one bp).mpr (th.trans ab))
  have zp : 0<z := sub_pos.mpr ((div_lt_one cp).mpr (th.trans (ab.trans bc)))
  have rt : x*y+y*z+z*x+2*x*y*z=1 := root
  have bound (x y z u v w : ℝ) (nn : 0≤x ∧ 0≤y ∧ 0≤z)
      (h₁ : u^2≤x*y) (h₂ : v^2≤y*z) (h₃ : w^2≤z*x) : |u*v*w|≤x*y*z := by
    apply (sq_le_sq₀ (abs_nonneg _) (by obtain ⟨_,_,_⟩ := nn; positivity)).mp; rw [sq_abs]
    have j := mul_le_mul h₁ h₂ (sq_nonneg v) (mul_nonneg nn.1 nn.2.1)
    nlinarith only [mul_le_mul j h₃ (sq_nonneg w) (mul_nonneg (mul_nonneg nn.1 nn.2.1)
      (mul_nonneg nn.2.1 nn.2.2))]
  have prod (u v w : ℝ) (u₂ : u^2=x*y) (v₂ : v^2=y*z) (w₂ : w^2=z*x) (neg : u*v*w<0) :
      u*v*w= -(x*y*z) := by
    have sq : (-(u*v*w))^2=(x*y*z)^2 := by rw [neg_sq,mul_pow,mul_pow,u₂,v₂,w₂]; ring
    linarith only [(sq_eq_sq₀ (neg_nonneg.mpr neg.le) (by positivity)).mp sq]
  have exact' u v w : fits t u v w ↔ u^2=x*y ∧ v^2=y*z ∧ w^2=z*x ∧ u*v*w<0 := by
    constructor
    · rintro ⟨det,h₁,h₂,h₃⟩; change _≤x*y at h₁; change _≤y*z at h₂; change _≤z*x at h₃
      have low := (abs_le.mp (bound x y z u v w ⟨xp.le,yp.le,zp.le⟩ h₁ h₂ h₃)).1
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [det,rt,h₁,h₂,h₃,low,mul_pos (mul_pos xp yp) zp]
    · rintro ⟨u₂,v₂,w₂,neg⟩; refine ⟨?_,u₂.le,v₂.le,w₂.le⟩
      linear_combination -rt-u₂-v₂-w₂+2*(prod u v w u₂ v₂ w₂ neg)
  refine ⟨t,⟨tl,th⟩,root,⟨?_,?_⟩,exact'⟩
  · refine ⟨⟨tl.le,th.le⟩,-Real.sqrt (x*y),Real.sqrt (y*z),Real.sqrt (z*x),(exact' ..).mpr ?_⟩
    rw [neg_sq]; exact ⟨Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (neg_neg_of_pos (Real.sqrt_pos.mpr (mul_pos xp yp))) (Real.sqrt_pos.mpr (mul_pos yp zp)))
        (Real.sqrt_pos.mpr (mul_pos zp xp))⟩
  · rintro s ⟨si,u,v,w,det,h₁,h₂,h₃⟩; by_contra! lt
    let X' := X a s; let Y := X b s; let Z := X c s
    have pp : 0≤X' ∧ 0≤Y ∧ 0≤Z := ⟨nn a le_rfl ap s si.2,nn b ab.le bp s si.2,
      nn c (ab.trans bc).le cp s si.2⟩
    have a' : X'<x := mono a ap t s lt; have b' : Y<y := mono b bp t s lt
    have c' : Z<z := mono c cp t s lt; have low := (abs_le.mp (bound _ _ _ _ _ _ pp h₁ h₂ h₃)).1
    have xy : X'*Y<x*y := lt_of_le_of_lt (mul_le_mul_of_nonneg_left b'.le pp.1)
      (mul_lt_mul_of_pos_right a' yp)
    have yz := mul_le_mul b'.le c'.le pp.2.2 yp.le; have zx := mul_le_mul c'.le a'.le pp.1 zp.le
    have xyz := mul_le_mul xy.le c'.le pp.2.2 (mul_pos xp yp).le
    change _≤X'*Y at h₁; change _≤Y*Z at h₂; change _≤Z*X' at h₃
    nlinarith only [rt,det,h₁,h₂,h₃,low,xy,yz,zx,xyz]

end InformationTheory
