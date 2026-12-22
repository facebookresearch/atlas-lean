/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **The mean–median gap calibrates asymmetric Laplace scales but loses quadratic resolution.**
For an asymmetric Laplace distribution with left scale $b$ below the right scale $a$,
let $t=b/a$. Subtracting the median from the mean and dividing by the standard
deviation gives $F(t)$ below. Its possible values form exactly the open interval
$(0,1-\log 2)$, each occurring at a unique scale ratio. The shortfall from the upper
endpoint is bounded above and below by positive multiples of $t^2$, so a very short
left scale is poorly resolved even when the orientation is known.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes a uniform rank variable on the unit
interval. The asymmetric Laplace quantile calibration is proved here. -/
theorem laplace_mean_median_shape :
    let K := 1-log 2; let F := fun t : ℝ => (K+log (1+t)-t)/sqrt (1+t^2)
    StrictAntiOn F (Icc 0 1) ∧ (∀ y : ℝ,(∃! t,t∈Ioo (0:ℝ) 1 ∧ F t=y) ↔ y∈Ioo 0 K) ∧
      ∀ t∈Icc (0:ℝ) 1,t^2/(4*sqrt 2)≤K-F t ∧ K-F t≤(1+K)*t^2/2 := by
  intro K F; have kpos : 0<K := by
    dsimp only [K]; linarith only [log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)]
  have logbounds t (ht : t∈Icc (0:ℝ) 1) : t^2/4≤t-log (1+t) ∧ t-log (1+t)≤t^2/2 := by
    have mono (u : ℝ) (s : ℝ) :
        let G := fun x : ℝ => u*(x-log (1+x)-s*x^2)
        (∀ x∈Ioo (0:ℝ) 1,0≤u*x*(1/(1+x)-2*s)) → G 0≤G t := by
      intro G good
      have cnt : ContinuousOn G (Icc 0 1) := by
        intro x hx; dsimp only [G]; have p : 0<1+x := by linarith only [hx.1]
        fun_prop (disch := positivity)
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cnt _ _
        (show (0:ℝ)∈Icc 0 1 by norm_num) ht ht.1
      · intro x hx; rw [interior_Icc] at hx; have p : 0<1+x := by linarith only [hx.1]
        dsimp only [G]; fun_prop (disch := positivity)
      intro x hx; rw [interior_Icc] at hx; have p : 0<1+x := by linarith only [hx.1]
      have der := (((hasDerivAt_id x).sub (((hasDerivAt_id x).const_add 1).log p.ne')).sub
        ((hasDerivAt_pow 2 x).const_mul s)).const_mul u
      rw [show deriv G x=_ from der.deriv]; convert good x hx using 1
      dsimp only [id_eq]; field_simp [p.ne']; ring
    have l := mono 1 (1/4) (fun x hx => by
      have p : 0<1+x := by linarith only [hx.1]
      apply mul_nonneg (by linarith only [hx.1])
      have d := (le_div_iff₀ p).mpr (show (1/2)*(1+x)≤1 by linarith only [hx.2]); linarith only [d])
    have r := mono (-1) (1/2) (fun x hx => by
      have d : 1/(1+x)≤1 := (div_le_one (by linarith only [hx.1])).mpr (by linarith only [hx.1])
      nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr d)])
    simp only [add_zero,log_one,sub_zero,zero_pow (by decide : 2≠0),mul_zero] at l r
    exact ⟨by linarith only [l],by linarith only [r]⟩
  let B := fun x : ℝ => K+log (1+x)-x
  have num : StrictAntiOn B (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · intro x hx; dsimp only [B]; have p : 0<1+x := by linarith only [hx.1]
      fun_prop (disch := positivity)
    · intro x hx; rw [interior_Icc] at hx; have p : 1<1+x := by linarith only [hx.1]
      have der := (((hasDerivAt_id x).const_add 1).log (zero_lt_one.trans p).ne').const_add K
      rw [show deriv B x=_ from (der.sub (hasDerivAt_id x)).deriv]; dsimp only [id_eq]
      have eq := (div_lt_one (zero_lt_one.trans p)).mpr p; linarith only [eq]
  have B1 : B 1=0 := by norm_num [B,K]
  have zp x : 0<sqrt (1+x^2) := sqrt_pos.mpr (by positivity)
  have mono : StrictAntiOn F (Icc 0 1) := by
    intro x hx y hy xy; have left := num hx hy xy
    have nn := num.antitoneOn hy (show (1:ℝ)∈Icc 0 1 by norm_num) hy.2; rw [B1] at nn
    change B y/sqrt (1+y^2)<B x/sqrt (1+x^2)
    apply (div_lt_div_iff₀ (zp _) (zp _)).mpr
    have den : sqrt (1+x^2)≤sqrt (1+y^2) := sqrt_le_sqrt
      (by nlinarith only [sq_nonneg (y-x),mul_nonneg hx.1 (sub_nonneg.mpr xy.le)])
    exact (mul_le_mul_of_nonneg_left den nn).trans_lt (mul_lt_mul_of_pos_right left (zp _))
  have cont : ContinuousOn F (Icc 0 1) := by
    intro x hx; dsimp only [F]; have p : 0<1+x := by linarith only [hx.1]
    fun_prop (disch := positivity)
  have zero : F 0=K := by simp [F]
  have one : F 1=0 := by norm_num [F,K]
  refine ⟨mono,fun y => ⟨?_,?_⟩,?_⟩
  · rintro ⟨t,⟨ht,e⟩,_⟩; rw [←e,←one,←zero]
    exact ⟨mono ⟨ht.1.le,ht.2.le⟩ ⟨by norm_num,le_rfl⟩ ht.2,
      mono ⟨le_rfl,by norm_num⟩ ⟨ht.1.le,ht.2.le⟩ ht.1⟩
  · intro h; obtain ⟨t,ht,e⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) cont
      (show y∈Icc (F 1) (F 0) from ⟨one ▸ h.1.le,zero ▸ h.2.le⟩)
    have lo := lt_of_le_of_ne ht.1 (by rintro rfl; linarith only [e,zero,h.2])
    have hi := lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [e,one,h.1])
    exact ⟨t,⟨⟨lo,hi⟩,e⟩,fun u hu => mono.injOn ⟨hu.1.1.le,hu.1.2.le⟩ ht (hu.2.trans e.symm)⟩
  · intro t ht; let z := sqrt (1+t^2); have zz : z^2=1+t^2 := sq_sqrt (by positivity)
    have zl : 1≤z := by nlinarith only [zz,sq_nonneg t,zp t]
    have zh : z≤sqrt 2 := sqrt_le_sqrt
      (by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.2])
    have rs := logbounds t ht
    have val : (K-F t)*z=K*(z-1)+(t-log (1+t)) := by
      dsimp only [F]; change (K-_/z)*z=_; field_simp [(zp t).ne']; ring
    have ge : 0≤K-F t := by
      apply nonneg_of_mul_nonneg_left (b := z) _ (zp t)
      linarith only [val,rs.1,sq_nonneg t,mul_nonneg kpos.le (sub_nonneg.mpr zl)]
    constructor
    · apply (div_le_iff₀ (by positivity : 0<4*sqrt 2)).mpr
      nlinarith only [val,rs.1,mul_nonneg kpos.le (sub_nonneg.mpr zl),
        mul_nonneg ge (sub_nonneg.mpr zh)]
    · have bound : z-1≤t^2/2 := by nlinarith only [zz,sq_nonneg (z-1)]
      nlinarith only [val,rs.2,mul_le_mul_of_nonneg_left bound kpos.le,
        mul_nonneg ge (sub_nonneg.mpr zl)]

end MathlibExt.Probability
