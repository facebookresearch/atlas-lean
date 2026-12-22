/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set intervalIntegral

/-- **A Gaussian shell with prescribed radius ratio has a unique optimal scale.**
In dimension $d=k+1$, write $f(x)=x^k e^{-x^2/2}$ for the radial density without its
normalizing constant. Fix $b>1$. The mass between radii $x$ and $bx$ over $x\ge0$ is
uniquely maximized at $a=\sqrt{2d\log b/(b^2-1)}$. The shell strictly straddles $\sqrt d$.
Its optimal mass, as a function of $b$, has derivative $a f(ba)>0$. These conclusions
include dimension one. The marginal gain in mass per unit of log radius ratio decreases strictly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.17(a–b), p. 372, asks about Gaussian surface area of spheres
and its peak. The best finite shell of a given radius ratio and its coverage derivative are
proved here. -/
theorem gaussian_ratio_shell (k : ℕ) :
    let d := (k:ℝ)+1
    let f := fun x : ℝ => x^k*exp (-(x^2)/2)
    let mass := fun b x : ℝ => ∫ z in x..b*x,f z
    let a := fun b : ℝ => √(2*d*log b/(b^2-1))
    ∀ b : ℝ,1<b → 0<a b ∧ a b<√d ∧ √d<b*a b ∧
      (∀ x≥0,mass b x≤mass b (a b) ∧ (mass b x=mass b (a b) ↔ x=a b)) ∧
      HasDerivAt (fun t => mass t (a t)) (a b*f (b*a b)) b ∧
      ∀ c>b,(c*a c)*f (c*a c)<(b*a b)*f (b*a b) := by
  intro d f mass a b hb
  have pb : 0<b := by linarith only [hb]
  have pd : 0<d := by dsimp only [d]; positivity
  have lb := log_pos hb
  have hden : 0<b^2-1 := by
    nlinarith only [mul_pos (sub_pos.mpr hb) (show 0<b+1 by linarith)]
  have arg := div_pos (mul_pos (mul_pos two_pos pd) lb) hden
  have pa : 0<a b := sqrt_pos.mpr arg
  have hit : (a b)^2*(b^2-1)=2*d*log b := by
    dsimp only [a]; rw [sq_sqrt arg.le,div_mul_cancel₀ _ hden.ne']
  have cf : Continuous f := by dsimp only [f]; fun_prop
  let G := fun x : ℝ => ∫ z in 0..x,f z
  have der x : HasDerivAt G (f x) x := integral_hasDerivAt_right (cf.intervalIntegrable ..)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have rep t x : mass t x=G (t*x)-G x := by
    have e := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (cf.intervalIntegrable 0 x) (cf.intervalIntegrable x (t*x))
    dsimp only [G,mass]; linarith only [e]
  have md x : HasDerivAt (mass b) (b*f (b*x)-f x) x := by
    rw [show mass b=fun x => G (b*x)-G x from funext (rep b)]
    exact (((der (b*x)).comp x
      ((hasDerivAt_id x).const_mul b)).sub (der x)).congr_deriv (by simp; ring)
  have balance x (px : 0<x) : log (b*f (b*x))-log (f x)=d*log b-(b^2-1)*x^2/2 := by
    dsimp only [f,d]
    rw [log_mul pb.ne' (mul_pos (pow_pos (mul_pos pb px) _) (exp_pos _)).ne',
      log_mul (pow_ne_zero _ (mul_pos pb px).ne') (exp_pos _).ne',
      log_mul (pow_ne_zero _ px.ne') (exp_pos _).ne',
      log_pow,log_pow,log_mul pb.ne' px.ne',log_exp,log_exp]; ring
  have fp x (px : 0<x) : 0<f x := mul_pos (pow_pos px _) (exp_pos _)
  have up : StrictMonoOn (mass b) (Icc 0 (a b)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x _ => (md x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(md x).deriv]; apply sub_pos.mpr
    apply lt_of_not_ge; intro le; have e := log_le_log (mul_pos pb (fp _ (mul_pos pb hx.1))) le
    nlinarith only [balance x hx.1,e,hit,mul_pos hden
      (sub_pos.mpr (pow_lt_pow_left₀ hx.2 hx.1.le two_ne_zero))]
  have down : StrictAntiOn (mass b) (Ici (a b)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (md x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; have px := pa.trans hx; rw [(md x).deriv]
    apply sub_neg.mpr
    apply lt_of_not_ge; intro le; have e := log_le_log (fp x px) le
    nlinarith only [balance x px,e,hit,mul_pos hden
      (sub_pos.mpr (pow_lt_pow_left₀ hx pa.le two_ne_zero))]
  have equality : b*f (b*a b)=f (a b) := log_injOn_pos (mul_pos pb (fp _ (mul_pos pb pa))) (fp _ pa)
    (by linarith only [balance _ pa,hit])
  have b2 := sq_pos_of_pos pb; have big : 1<b^2 := by linarith only [hden]
  have u := log_lt_sub_one_of_pos b2 (ne_of_gt big); rw [log_pow] at u
  have l := log_lt_sub_one_of_pos (inv_pos.mpr b2) (ne_of_lt ((inv_lt_one₀ b2).mpr big))
  rw [log_inv,log_pow] at l
  have z := (mul_lt_mul_of_pos_right l b2); rw [sub_mul,inv_mul_cancel₀ b2.ne',one_mul] at z
  norm_num at u z
  have sd := sq_sqrt pd.le
  have outside : √d<b*a b := by
    by_contra! h; have v := mul_lt_mul_of_pos_left z pd
    have g := pow_le_pow_left₀ (mul_pos pb pa).le h 2; rw [sd,mul_pow] at g
    have hit₂ : b^2*(a b^2*(b^2-1))=b^2*(2*d*log b) := congrArg (b^2*·) hit
    nlinarith only [v,mul_le_mul_of_nonneg_right g hden.le,hit₂]
  refine ⟨pa,?_,?_,?_,?_,?_⟩
  · by_contra! h; have g := pow_le_pow_left₀ (sqrt_nonneg _) h 2; rw [sd] at g
    nlinarith only [hit,mul_lt_mul_of_pos_left u pd,mul_le_mul_of_nonneg_right g hden.le]
  · exact outside
  · intro x hx; rcases lt_trichotomy x (a b) with less|eq|more
    · have e := up ⟨hx,less.le⟩ ⟨pa.le,le_rfl⟩ less
      exact ⟨e.le,⟨fun h => False.elim (e.ne h),fun h => h ▸ rfl⟩⟩
    · simp [eq]
    · have e := down le_rfl more.le more
      exact ⟨e.le,⟨fun h => False.elim (e.ne h),fun h => h ▸ rfl⟩⟩
  · have da : DifferentiableAt ℝ a b := by
      dsimp only [a]; fun_prop (disch := first | exact hden.ne' | exact pb.ne' | exact arg.ne')
    have e := ((der (b*a b)).comp b ((hasDerivAt_id b).mul da.hasDerivAt)).sub
      ((der (a b)).comp b da.hasDerivAt)
    simp_rw [rep]; apply e.congr_deriv; dsimp only [id_eq]; linear_combination deriv a b*equality
  · intro c bc
    let U := fun t : ℝ => t^2*log t/(t^2-1)
    have diffU t (ht : 1<t) : HasDerivAt U (t*(t^2-1-2*log t)/(t^2-1)^2) t := by
      have positive := zero_lt_one.trans ht
      have nz : t^2-1≠0 := by nlinarith only [mul_pos (sub_pos.mpr ht) (show 0<t+1 by linarith)]
      apply ((((hasDerivAt_id t).pow 2).mul (hasDerivAt_log positive.ne')).div
        (((hasDerivAt_id t).pow 2).sub_const 1) nz).congr_deriv
      simp only [Pi.pow_apply,Pi.mul_apply,id_eq,Nat.cast_ofNat] at *
      field_simp [positive.ne',nz]; ring
    have inc : StrictMonoOn U (Ioi 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _)
        (fun t ht => (diffU t ht).continuousAt.continuousWithinAt)
      intro t ht; rw [interior_Ioi] at ht; rw [(diffU t ht).deriv]
      have pos := zero_lt_one.trans (show 1<t from ht)
      have gap := log_lt_sub_one_of_pos (sq_pos_of_pos pos) (ne_of_gt (one_lt_pow₀ ht two_ne_zero))
      rw [log_pow] at gap; norm_num at gap
      exact div_pos (mul_pos pos (by linarith only [gap]))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ ht two_ne_zero))))
    have identity t (ht : 1<t) : (t*a t)^2=2*d*U t := by
      have tpos := zero_lt_one.trans ht; have nz := sub_pos.mpr (one_lt_pow₀ ht two_ne_zero)
      dsimp only [a,U]
      rw [mul_pow,sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) pd.le)
        (log_pos ht).le) nz.le)]; ring
    have sq := mul_lt_mul_of_pos_left (inc hb (hb.trans bc) bc) (mul_pos two_pos pd)
    rw [←identity b hb,←identity c (hb.trans bc)] at sq
    have rad : b*a b<c*a c := by
      have non : 0≤c*a c := mul_nonneg (pb.trans bc).le (sqrt_nonneg _)
      by_contra! le; exact sq.not_ge (pow_le_pow_left₀ non le 2)
    have decrease : StrictAntiOn (fun t : ℝ => t*f t) (Ioi (√d)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi _) (by dsimp only [f]; fun_prop)
      intro t ht; rw [interior_Ioi] at ht
      have positive := (sqrt_nonneg d).trans_lt (show √d<t from ht)
      have eq : (fun t => t*f t)=fun t : ℝ => t^(k+1)*exp (-(t^2)/2) := by
        ext t; dsimp [f]; rw [pow_succ]; ring
      rw [eq]
      have deriv := ((hasDerivAt_id t).pow (k+1)).mul
        ((((hasDerivAt_id t).pow 2).neg.div_const 2).exp)
      change _root_.deriv (id^(k+1)*(fun x : ℝ => exp ((-id^2) x/2))) t<0
      rw [deriv.deriv]; simp only [Pi.pow_apply,Pi.neg_apply,id_eq]
      simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_one]
      have above := pow_lt_pow_left₀ (show √d<t from ht) (sqrt_nonneg d) two_ne_zero
      rw [sd] at above; dsimp only [d] at above
      have neg := mul_neg_of_neg_of_pos (sub_neg.mpr above)
        (mul_pos (pow_pos positive k) (exp_pos (-(t^2)/2)))
      norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat] at *
      rw [pow_succ t k]; nlinarith only [neg]
    exact decrease outside (outside.trans rad) rad

end MathlibExt.Probability
