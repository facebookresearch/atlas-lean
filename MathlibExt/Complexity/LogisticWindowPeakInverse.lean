/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Filter Topology

/-- **The height and radius of a centered logistic coverage gap identify both scales.**
At half-slope $a>0$ the probability of a centered window of radius $t$ is
$\tanh(at)$. Compare two slopes $0<a<b$. The coverage advantage of the steeper law
has exactly one maximizing positive radius. Across pairs of scales the peak height
strictly orders the slope ratios; the maximizing radius then distinguishes the overall
scale. No separate reading of either law's coverage is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.57, p. 352, uses a real interval to test a random
variable. The scale inverse obtained from the largest centered-window probability gap for
logistic laws is proved here. -/
theorem logistic_window_peak_inverse (a b : ℝ) (pa : 0 < a) (ab : a < b) :
    let W := fun a b t : ℝ => tanh (b*t)-tanh (a*t)
    let best := fun a b t => 0<t ∧ ∀ s>0,W a b s≤W a b t ∧ (W a b s=W a b t ↔ s=t)
    (∃ t,best a b t) ∧ ∀ A B t : ℝ,0<A → A<B → best a b t → best A B t →
      W a b t=W A B t → a=A ∧ b=B := by
  intro W best
  have dt x : HasDerivAt tanh (1/cosh x^2) x := by
    have d := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
    convert d using 1
    · funext t; exact tanh_eq_sinh_div_cosh t
    · congr 1; linear_combination -(cosh_sq_sub_sinh_sq x)
  have up : StrictMono tanh := strictMono_of_deriv_pos fun t => by rw [(dt t).deriv]; positivity
  have unique (u v : ℝ) (pu : 0<u) (uv : u<v) : ∃ t,best u v t := by
    let R := fun t : ℝ => cosh (v*t)/cosh (u*t)
    have der z t : HasDerivAt (fun x => cosh (z*x)) (sinh (z*t)*z) t := by
      convert ((hasDerivAt_cosh (z*t)).comp t ((hasDerivAt_id t).const_mul z)) using 1 <;>
        first | rfl | simp
    have dr t : HasDerivAt R _ t := (der v t).div (der u t) (cosh_pos _).ne'
    have cr : Continuous R := continuous_iff_continuousAt.mpr fun t => dr t |>.continuousAt
    have inc : StrictMonoOn R (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) cr.continuousOn; intro t ht
      rw [interior_Ici] at ht; rw [(dr t).deriv]
      apply div_pos _ (sq_pos_of_pos (cosh_pos _)); have vt := up (mul_lt_mul_of_pos_right uv ht)
      have z := mul_lt_mul_of_pos_left vt pu; have p := sinh_pos_iff.mpr (mul_pos (pu.trans uv) ht)
      rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh] at vt
      have m := (div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)).mp vt
      nlinarith only [mul_pos pu (sub_pos.mpr m),mul_pos (sub_pos.mpr uv)
          (mul_pos p (cosh_pos (u*t)))]
    let k := sqrt (v/u); have kp : 0<k := sqrt_pos.mpr (div_pos (pu.trans uv) pu)
    have k2 : k^2*u=v := (eq_div_iff pu.ne').mp (sq_sqrt (div_pos (pu.trans uv) pu).le)
    have k1 : 1<k := by
      by_contra! no
      have h := mul_nonneg (sub_nonneg.mpr no) (show 0≤1+k by linarith)
      nlinarith only [mul_nonneg pu.le h,k2,uv]
    let h := log (2*k)/(v-u)
    have hpos : 0<h := div_pos (log_pos (by linarith only [k1])) (sub_pos.mpr uv)
    have large : k≤R h := by
      have e : exp ((v-u)*h)=2*k := by
        dsimp only [h]
        rw [mul_comm,div_mul_cancel₀ _ (sub_pos.mpr uv).ne',exp_log (by positivity)]
      have split : exp (v*h)=2*k*exp (u*h) := by rw [←e,←exp_add]; congr 1; ring
      apply (le_div_iff₀ (cosh_pos _)).mpr; rw [cosh_eq,cosh_eq,split]
      have low := exp_le_exp.mpr (show -(u*h)≤u*h by have := mul_pos pu hpos; linarith)
      nlinarith only [mul_nonneg kp.le (sub_nonneg.mpr low),exp_pos (-(v*h))]
    have r0 : R 0=1 := by simp [R]
    obtain ⟨t,ht,root⟩ := intermediate_value_Icc hpos.le cr.continuousOn
      (show k∈Icc (R 0) (R h) by rw [r0]; exact ⟨k1.le,large⟩)
    have tp : 0<t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith only [root,r0,k1])
    have dw z s : HasDerivAt (fun x => tanh (z*x)) (z/cosh (z*s)^2) s := by
      convert (dt (z*s)).comp s ((hasDerivAt_id s).const_mul z) using 1 <;>
        first | rfl | (simp only [mul_one]; ring)
    have D s : HasDerivAt (W u v) _ s := (dw v s).sub (dw u s)
    have cc : Continuous (W u v) := continuous_iff_continuousAt.mpr fun s => (D s).continuousAt
    have sign s : deriv (W u v) s=(u*(k+R s))*(k-R s)/cosh (v*s)^2 := by
      rw [(D s).deriv]; dsimp only [R]; field_simp [(cosh_pos _).ne']
      linear_combination -(cosh (s*u))^2*k2
    have mult s : 0<u*(k+R s) := mul_pos pu (add_pos kp (div_pos (cosh_pos _) (cosh_pos _)))
    have rise : StrictMonoOn (W u v) (Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) cc.continuousOn
      intro s hs; rw [interior_Icc] at hs
      rw [sign]; exact div_pos
        (mul_pos (mult s) (sub_pos.mpr ((inc hs.1.le tp.le hs.2).trans_eq root)))
        (sq_pos_of_pos (cosh_pos _))
    have fall : StrictAntiOn (W u v) (Ici t) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) cc.continuousOn
      intro s hs; rw [interior_Ici] at hs
      rw [sign]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mult s)
        (sub_neg.mpr (root ▸ inc tp.le (tp.trans hs).le hs))) (sq_pos_of_pos (cosh_pos _))
    refine ⟨t,tp,fun s ps => ?_⟩; rcases lt_trichotomy s t with l|rfl|r
    · have h := rise ⟨ps.le,l.le⟩ ⟨tp.le,le_rfl⟩ l; exact ⟨h.le,iff_of_false h.ne l.ne⟩
    · exact ⟨le_rfl,iff_of_true rfl rfl⟩
    · have h := fall (show t∈Ici t from le_rfl) r.le r; exact ⟨h.le,iff_of_false h.ne r.ne'⟩
  refine ⟨unique a b pa ab,fun A B t pA AB h H equal => ?_⟩
  have no x y X Y (px : 0<x) (pX : 0<X) (ha : best x y t) (hb : best X Y t)
      (eq : W x y t=W X Y t) : ¬y*X<Y*x := by
    intro lt; let s := x*t/X; have ps : 0<s := div_pos (mul_pos px ha.1) pX
    have ux : X*s=x*t := by dsimp [s]; field_simp
    have v : y*t<Y*s := by
      dsimp [s]; rw [mul_div_assoc',lt_div_iff₀ pX]
      nlinarith only [mul_lt_mul_of_pos_right lt ha.1]
    have w := (hb.2 s ps).1; rw [←eq] at w; dsimp only [W] at w; rw [ux] at w
    linarith only [up v,w]
  have ratios := le_antisymm (le_of_not_gt (no A B a b pA pa H h equal.symm))
    (le_of_not_gt (no a b A B pa pA h H equal))
  let s := a*t/A; have ps : 0<s := div_pos (mul_pos pa h.1) pA
  have l : A*s=a*t := by dsimp [s]; field_simp
  have r : B*s=b*t := by dsimp [s]; field_simp; linear_combination -t*ratios
  have eq := (H.2 s ps).2.mp (by dsimp only [W] at equal ⊢; rw [l,r]; exact equal)
  rw [eq] at l; have aa := (mul_right_cancel₀ h.1.ne' l).symm
  rw [aa] at ratios; exact ⟨aa,mul_right_cancel₀ pA.ne' ratios⟩

end MathlibExt.Probability
