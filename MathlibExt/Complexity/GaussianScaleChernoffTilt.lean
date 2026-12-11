/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Real MeasureTheory ProbabilityTheory Set

/-- **The optimal Gaussian scale tilt has logarithmic-mean precision.**
Take distinct positive precisions $a<b$ and their variance reciprocals. For tilt $t$ in
$[0,1]$, the log affinity is half the difference between the interpolated log precision and
the log of the interpolated precision. The unique minimum occurs when the interpolated
precision equals $(b-a)/(\log b-\log a)$, strictly between $a$ and $b$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. For two
centered Gaussian densities of unequal positive variances, the exact power affinity and its
unique minimizing tilt in (0,1), expressed via the logarithmic mean of the precisions, are
proved here; these optimization statements are not in the notation. -/
theorem gaussian_scale_chernoff_tilt (u v : NNReal) (hu : u ≠ 0) (hv : v ≠ 0)
    (order : (u : ℝ)⁻¹ < (v : ℝ)⁻¹) :
    let a := (u:ℝ)⁻¹; let b := (v:ℝ)⁻¹
    let w := fun t : ℝ => (1-t)*a+t*b
    let Z := fun t : ℝ => ∫ x : ℝ,(gaussianPDFReal 0 u x)^(1-t)*(gaussianPDFReal 0 v x)^t
    let L := (b-a)/(log b-log a); let s := (L-a)/(b-a)
    (∀ t∈Icc (0:ℝ) 1,Z t=exp (((1-t)*log a+t*log b-log (w t))/2)) ∧
      L ∈ Ioo a b ∧ s ∈ Ioo (0:ℝ) 1 ∧ w s=L ∧
      ∀ t∈Icc (0:ℝ) 1,Z s≤Z t ∧ (Z s=Z t ↔ s=t) := by
  intro a b w Z L s
  have up : 0<(u:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hu)
  have vp : 0<(v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have ap : 0<a := inv_pos.mpr up; have bp := ap.trans order
  have wp t (ht : t∈Icc (0:ℝ) 1) : 0<w t := by
    dsimp only [w]; nlinarith only [ht.1,ap,mul_nonneg ht.1 (sub_nonneg.mpr order.le)]
  have lp (v : NNReal) (vp : 0<(v:ℝ)) (x : ℝ) :
      log (gaussianPDFReal 0 v x)=(log ((v:ℝ)⁻¹)-log (2*π)-(v:ℝ)⁻¹*x^2)/2 := by
    rw [gaussianPDFReal_def]; dsimp only
    rw [log_mul (inv_ne_zero (sqrt_pos.mpr (by positivity)).ne') (exp_pos _).ne',log_inv,
      log_sqrt (by positivity),log_mul (by positivity) vp.ne',log_exp,log_inv]
    simp only [sub_zero]; ring
  let F := fun t => ((1-t)*log a+t*log b-log (w t))/2
  have val t (ht : t∈Icc (0:ℝ) 1) : Z t=exp (F t) := by
    let c : NNReal := ⟨(w t)⁻¹,(inv_pos.mpr (wp t ht)).le⟩
    have cp : 0<(c:ℝ) := inv_pos.mpr (wp t ht); have cn : c≠0 := by exact_mod_cast cp.ne'
    have id x : (gaussianPDFReal 0 u x)^(1-t)*(gaussianPDFReal 0 v x)^t=
        exp (F t)*gaussianPDFReal 0 c x := by
      have pu := gaussianPDFReal_pos 0 u x hu
      have pv := gaussianPDFReal_pos 0 v x hv
      have pc := gaussianPDFReal_pos 0 c x cn
      apply log_injOn_pos (mul_pos (rpow_pos_of_pos pu _) (rpow_pos_of_pos pv _))
        (mul_pos (exp_pos _) pc)
      rw [log_mul (rpow_pos_of_pos pu _).ne' (rpow_pos_of_pos pv _).ne',
        log_mul (exp_pos _).ne' pc.ne',log_rpow pu,log_rpow pv,log_exp,lp _ up,lp _ vp,lp _ cp]
      change _=F t+(log (((w t)⁻¹)⁻¹)-log (2*π)-((w t)⁻¹)⁻¹*x^2)/2; rw [inv_inv]
      dsimp only [F,w,a,b]; ring
    dsimp only [Z]; simp_rw [id,integral_const_mul,integral_gaussianPDFReal_eq_one _ cn,mul_one]
  have gap := sub_pos.mpr order; have lg : 0<log b-log a := sub_pos.mpr (log_lt_log ap order)
  obtain ⟨z,hz,der⟩ := exists_hasDerivAt_eq_slope log (fun z => z⁻¹) order
    ((continuousOn_log.mono (fun x hx => (ap.trans_le hx.1).ne')))
    (fun x hx => hasDerivAt_log (ap.trans hx.1).ne')
  have zl : z=L := by
    dsimp only [L]; have zp := ap.trans hz.1
    have e := (eq_div_iff gap.ne').mp der
    have e2 := congrArg (fun y : ℝ => z*y) e
    rw [←mul_assoc,mul_inv_cancel₀ zp.ne',one_mul] at e2
    exact (eq_div_iff lg.ne').mpr e2.symm
  have inner : L∈Ioo a b := zl ▸ hz
  have hs : s∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr inner.1) gap,
    (div_lt_one gap).mpr (by linarith [inner.2])⟩
  have ws : w s=L := by
    have e : s*(b-a)=L-a := div_mul_cancel₀ _ gap.ne'
    dsimp only [w]; linarith only [e]
  refine ⟨val,inner,hs,ws,?_⟩; intro t ht
  rw [val _ ⟨hs.1.le,hs.2.le⟩,val _ ht,exp_le_exp,Real.exp_injective.eq_iff]
  have lpos := ap.trans inner.1; have h := log_le_sub_one_of_pos (div_pos (wp t ht) lpos)
  have diff : 2*(F t-F s)=w t/L-1-log (w t/L) := by
    rw [log_div (wp t ht).ne' lpos.ne']; dsimp only [F]; rw [ws]
    have e : L*(log b-log a)=b-a := div_mul_cancel₀ _ lg.ne'
    have d : w t-L=(t-s)*(b-a) := by rw [←ws]; dsimp only [w]; ring
    have z : (w t/L-1)=(t-s)*(log b-log a) := by
      apply (mul_right_cancel₀ lpos.ne' : _*L=_*L → _)
      rw [sub_mul,div_mul_cancel₀ _ lpos.ne',one_mul,d,mul_assoc,mul_comm _ L,e]
    linarith only [z]
  refine ⟨by linarith only [diff,h],⟨?_,fun eq => eq ▸ rfl⟩⟩
  intro eq; by_contra ne; have e : w t/L≠1 := by
    intro z; have v := (div_eq_one_iff_eq lpos.ne').mp z; rw [←ws] at v; dsimp only [w] at v
    apply ne; apply (mul_right_cancel₀ gap.ne' : _*(b-a)=_*(b-a) → _); linarith only [v]
  linarith only [eq,diff,log_lt_sub_one_of_pos (div_pos (wp t ht) lpos) e]

end MathlibExt.Probability
