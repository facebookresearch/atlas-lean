/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Two gap thresholds separate Weibull shape from within-pair copying.**
A pair is copied exactly, or else fresh with independent Weibull readings of a common shape
and a common, possibly pair-specific, scale. Test whether the larger reading exceeds $r$
times the smaller, then repeat with $r^2$, where $r>1$. In unit exponential coordinates
these multipliers are $q=r^k$ and $q^2$, with $k$ the shape. For interior observed rates
$0<y<x<1$, feasibility requires and suffices that $y\ge x^2/(x^2-2x+2)$. The readings
identify both $q$ and the fresh fraction; the lower boundary means no copying at all.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential observations).
Proved here: copy-adjusted two-threshold feasibility and recovery in exponential coordinates.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem copied_weibull_ratio_inverse (x y : ℝ) (yp : 0 < y) (yx : y < x) (xu : x < 1) :
    let T := fun q f : ℝ => 2*f*(∫ t in Ioi (0:ℝ),exp (-t)*exp (-q*t))
    let Q := (x+sqrt (x^2+4*y*(x-y)))/(2*y); let F := x*(1+Q)/2
    let edge := x^2/(x^2-2*x+2)
    let fits := fun q f : ℝ => 1<q ∧ 0<f ∧ f≤1 ∧ T q f=x ∧ T (q^2) f=y
    (∀ q>0,∀ f,T q f=2*f/(1+q)) ∧ Q>1 ∧
      (∀ q f,fits q f ↔ edge≤y ∧ q=Q ∧ f=F) ∧ (edge=y ↔ F=1) ∧
      ∀ r>1,∀ k : ℝ,r^k=Q → k=log Q/log r := by
  intro T Q F edge fits
  have xp := yp.trans yx
  have law q (qp : 0<q) f : T q f=2*f/(1+q) := by
    dsimp only [T]
    have row t : exp (-t)*exp (-q*t)=exp (-(1+q)*t) := by rw [←exp_add]; congr 1; ring
    simp_rw [row]
    rw [integral_exp_mul_Ioi (a:= -(1+q)) (neg_lt_zero.mpr (by positivity))]
    simp only [mul_zero,exp_zero,neg_div_neg_eq]; ring
  let d := sqrt (x^2+4*y*(x-y)); have dr : d^2=x^2+4*y*(x-y) := sq_sqrt (by positivity)
  have xl : x<d := by
    apply (sq_lt_sq₀ xp.le (sqrt_nonneg _)).mp; rw [dr]; linarith only [mul_pos yp (sub_pos.mpr yx)]
  have qhi : 1<Q := (one_lt_div (by positivity : 0<2*y)).mpr (by
    change 2*y<x+d; linarith only [xl,yx])
  have qp := zero_lt_one.trans qhi
  have quad : y*Q^2-x*Q+y-x=0 := by
    change y*((x+d)/(2*y))^2-x*((x+d)/(2*y))+y-x=0
    field_simp; nlinarith only [dr]
  let h := fun q : ℝ => (1+q)/(1+q^2)
  have anti : StrictAntiOn h (Ici 1) := by
    intro a ha b hb ab; change 1≤a at ha; change 1≤b at hb
    dsimp only [h]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have pos : 0<a+b+a*b-1 := by
      nlinarith only [ha,ab,mul_nonneg (by linarith only [ha] : 0≤a)
        (by linarith only [hb] : 0≤b)]
    nlinarith only [mul_pos (sub_pos.mpr ab) pos]
  let M := 2/x-1
  have mp : 1<M := by
    dsimp only [M]; rw [lt_sub_iff_add_lt,lt_div_iff₀ xp]; linarith only [xu]
  have qeq : x*h Q=y := by dsimp only [h]; field_simp; linarith only [quad]
  have en : 0<x^2-2*x+2 := by nlinarith only [sq_nonneg (x-1)]
  have boundary : x*h M=edge := by
    change x*((1+M)/(1+M^2))=x^2/(x^2-2*x+2); apply (eq_div_iff en.ne').mpr
    have z : 1+M^2≠0 := by positivity
    field_simp [z]; dsimp only [M]; field_simp; ring
  have lower : edge≤y ↔ F≤1 := by
    rw [←boundary,←qeq,mul_le_mul_iff_right₀ xp,anti.le_iff_ge mp.le qhi.le]; dsimp only [F,M]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),le_sub_iff_add_le,le_div_iff₀ xp]
    constructor <;> intro e <;> linarith only [e]
  have eq : edge=y ↔ F=1 := by
    rw [←boundary,←qeq,mul_right_inj' xp.ne',anti.injOn.eq_iff mp.le qhi.le]; dsimp only [F,M]
    rw [div_eq_iff (by norm_num : (2:ℝ)≠0)]; constructor
    · intro same; rw [←same]; field_simp; ring
    · intro z; field_simp; linarith only [z]
  refine ⟨law,qhi,?_,eq,?_⟩
  · intro q f; constructor
    · rintro ⟨g,fp,fu,one,two⟩; have pos := zero_lt_one.trans g
      rw [law _ pos] at one; rw [law _ (sq_pos_of_pos pos)] at two
      have zz : x*h q=y := by dsimp only [h]; rw [←one,←two]; field_simp
      have same := anti.injOn g.le qhi.le ((mul_right_inj' xp.ne').mp (zz.trans qeq.symm)); subst q
      have fs : f=F := by
        dsimp only [F]; linarith only [(div_eq_iff (by positivity : 1+Q≠0)).mp one]
      exact ⟨lower.mpr (fs ▸ fu),rfl,fs⟩
    · rintro ⟨yes,rfl,rfl⟩; refine ⟨qhi,by dsimp only [F]; positivity,lower.mp yes,?_,?_⟩
      · rw [law _ qp]; dsimp only [F]; field_simp
      · rw [law _ (sq_pos_of_pos qp),←qeq]; dsimp only [F,h]; ring
  · intro r rp k e; apply (eq_div_iff (log_pos rp).ne').mpr
    rw [←e,log_rpow (zero_lt_one.trans rp)]

end InformationTheory
