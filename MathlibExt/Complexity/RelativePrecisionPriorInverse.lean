/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Relative predictive odds in three bins determine absolute precision and class priors.**
For a known positive confusion table let $k_i>0$ be the reported precision odds in
output bin $i$, known up to one factor $t$. Divide the false-label contributions in
each bin by its own diagonal entry and multiply by $k_i$, giving off-diagonal row
coefficients $(a,b),(c,d),(e,f)$. Priors $x,y,z$ then solve $x=t(ay+bz)$,
$y=t(cx+dz)$ and $z=t(ex+fy)$. For every positive coefficient choice, a strictly
increasing cubic fixes $t$ and there is exactly one positive unit-sum prior. The
criterion does not require the true prevalence in any of the three classes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive reference law on a finite
alphabet. Recovery of ternary class priors and absolute predictive odds from only relative
classwise odds is proved here. -/
theorem relative_precision_prior_inverse (a b c d e f : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pc : 0 < c) (pd : 0 < d) (pe : 0 < e) (pf : 0 < f) :
    let A := a*c+b*e+d*f; let B := a*d*e+b*c*f
    let P := fun t : ℝ => A*t^2+B*t^3
    let X := fun t => t*(b+t*a*d)/(1-t^2*a*c)
    let Y := fun t => t*(d+t*c*b)/(1-t^2*a*c)
    let Z := fun t => 1/(1+X t+Y t)
    let ok := fun t x y z => 0<t ∧ 0<x ∧ 0<y ∧ 0<z ∧ x+y+z=1 ∧
      x=t*(a*y+b*z) ∧ y=t*(c*x+d*z) ∧ z=t*(e*x+f*y)
    (∃! t,0<t ∧ P t=1) ∧ ∀ t x y z,ok t x y z ↔
      0<t ∧ P t=1 ∧ x=Z t*X t ∧ y=Z t*Y t ∧ z=Z t := by
  intro A B P X Y Z ok
  have pA : 0<A := by dsimp only [A]; positivity
  have pB : 0<B := by dsimp only [B]; positivity
  have increasing : StrictMonoOn P (Set.Ici 0) := by
    intro x hx y hy lt; dsimp only [P]; exact add_lt_add
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt hx (by decide)) pA)
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt hx (by decide)) pB)
  have denom t (pt : 0<t) (root : P t=1) : 0<1-t^2*a*c := by
    dsimp only [P,A,B] at root
    nlinarith only [root,mul_pos (sq_pos_of_pos pt) (mul_pos pb pe),
      mul_pos (sq_pos_of_pos pt) (mul_pos pd pf),mul_pos (pow_pos pt 3) pB]
  constructor
  · let H := 1+1/A; have ph : 0<H := by dsimp only [H]; positivity
    have upper : 1<P H := by
      have t : 1<A*H^2 := by dsimp only [H]; field_simp [pA]; nlinarith only [pA,sq_nonneg A]
      dsimp only [P]; linarith only [t,mul_pos pB (pow_pos ph 3)]
    obtain ⟨t,ht,hit⟩ := intermediate_value_Icc ph.le (f := P) (by dsimp only [P]; fun_prop)
      (show (1:ℝ)∈Set.Icc (P 0) (P H) by exact ⟨by simp [P],upper.le⟩)
    have pt : 0<t := ht.1.lt_of_ne (by rintro rfl; norm_num [P] at hit)
    exact ⟨t,⟨pt,hit⟩,fun s h => increasing.injOn h.1.le pt.le (h.2.trans hit.symm)⟩
  · intro t x y z; constructor
    · rintro ⟨pt,px,py,pz,unit,xx,yy,zz⟩
      have root : P t=1 := by
        apply mul_right_cancel₀ pz.ne'; dsimp only [P,A,B]
        linear_combination (-t*e-t^2*c*f)*xx+(-t*f-t^2*a*e)*yy+(t^2*a*c-1)*zz
      have den := denom t pt root
      have xeq : x=z*X t := by dsimp only [X]; field_simp [den.ne']; linear_combination xx+t*a*yy
      have yeq : y=z*Y t := by
        dsimp only [Y]; rw [←mul_div_assoc,eq_div_iff den.ne']; linear_combination yy+t*c*xx
      have zp : 0<1+X t+Y t := by dsimp only [X,Y]; positivity
      have zEq : z=Z t := (eq_div_iff zp.ne').mpr (by linarith only [unit,xeq,yeq])
      exact ⟨pt,root,zEq ▸ xeq,zEq ▸ yeq,zEq⟩
    · rintro ⟨pt,root,rfl,rfl,rfl⟩; have den := denom t pt root
      have px : 0<X t := div_pos (mul_pos pt (add_pos pb (mul_pos (mul_pos pt pa) pd))) den
      have py : 0<Y t := div_pos (mul_pos pt (add_pos pd (mul_pos (mul_pos pt pc) pb))) den
      have pz : 0<Z t := one_div_pos.mpr (by positivity)
      let V := 1-t^2*a*c
      have xd : X t*V=t*(b+t*a*d) := div_mul_cancel₀ _ den.ne'
      have yd : Y t*V=t*(d+t*c*b) := div_mul_cancel₀ _ den.ne'
      have xx : X t=t*(a*Y t+b) := by
        apply mul_right_cancel₀ den.ne'; change X t*V=t*(a*Y t+b)*V; dsimp only [V] at xd yd ⊢
        linear_combination xd-t*a*yd
      have yy : Y t=t*(c*X t+d) := by
        apply mul_right_cancel₀ den.ne'; change Y t*V=t*(c*X t+d)*V; dsimp only [V] at xd yd ⊢
        linear_combination yd-t*c*xd
      have last : 1=t*(e*X t+f*Y t) := by
        apply mul_right_cancel₀ den.ne'; change 1*V=t*(e*X t+f*Y t)*V
        dsimp only [V,P,A,B] at xd yd root ⊢; linear_combination -t*e*xd-t*f*yd-root
      refine ⟨pt,mul_pos pz px,mul_pos pz py,pz,?_,?_,?_,?_⟩
      · dsimp only [Z]; field_simp; ring
      · linear_combination (Z t)*xx
      · linear_combination (Z t)*yy
      · linear_combination (Z t)*last

end MathlibExt.Probability
