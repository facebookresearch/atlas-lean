/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Set
open scoped Topology

private lemma sinhLog {x : ℝ} (hx : 0 < x) (k : ℝ) :
    sinh (k*(-log x))=(1-x^(2*k))/(2*x^k) := by
  rw [sinh_eq,show k*(-log x)= -(log x*k) by ring,neg_neg,exp_neg, ← rpow_def_of_pos hx]
  rw [show 2*k=k+k by ring,rpow_add hx]; field_simp

/-- **Balanced and rare-symbol limits of the sharp single-alphabet noise rate.**
Fix a finite real exponent $q>2$. For smallest atom mass $p$ between zero and one half,
write $u=-\log(p/(1-p))$. The square root of $\sinh(u/q)/\sinh((1-1/q)u)$ tends
to $1/\sqrt{q-1}$ as $p$ increases to one half. As $p$ decreases to zero, the ratio
of this multiplier to $p^{1/2-1/q}$ tends to one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Remark 10.19, p. 292, concerning the balanced and rare-symbol limits of
(10.5) in Theorem 10.18, p. 291. The asymptotics concern the explicit multiplier, not a new
proof of the sharp hypercontractivity theorem. -/
theorem sharp_alphabet_rate_limits (q : ℝ) (hq : 2 < q) :
    let r := fun p : ℝ => let u := -log (p/(1-p)); sqrt (sinh ((1/q)*u)/sinh ((1-1/q)*u))
    Tendsto r (𝓝[<] (1/2:ℝ)) (𝓝 (1/sqrt (q-1))) ∧
      Tendsto (fun p => r p/p^(1/2-1/q)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  intro r; let a := 1/q; let b := 1-a; let d := 1/2-a
  let w := fun p : ℝ => p/(1-p); let u := fun p => -log (w p)
  have qp : 0<q := by linarith
  have ap : 0<a := one_div_pos.mpr qp
  have ab : a<1/2 := (div_lt_div_iff₀ qp (by norm_num)).mpr (by linarith)
  have bp : 0<b := by dsimp [b]; linarith
  have dp : 0<d := sub_pos.mpr ab
  have small p (h : p∈Ioo (0:ℝ) (1/2)) : 0<w p ∧ w p<1 :=
    ⟨div_pos h.1 (by linarith [h.2]),(div_lt_one (by linarith [h.2])).mpr (by linarith [h.2])⟩
  constructor
  · have at0 : Tendsto u (𝓝[<] (1/2:ℝ)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr; constructor
      · have c : ContinuousAt u (1/2:ℝ) := by dsimp [u,w]; fun_prop (disch := norm_num)
        have e : u (1/2)=0 := by norm_num [u,w]
        rw [← e]; exact c.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin,
          (eventually_gt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
          with p ph pl
        exact neg_pos.mpr (log_neg (small p ⟨pl,ph⟩).1 (small p ⟨pl,ph⟩).2)
    have sl (k : ℝ) : Tendsto (fun t : ℝ => (sinh (k*t))/t) (𝓝[>] 0) (𝓝 k) := by
      have h := ((hasDerivAt_id (0:ℝ)).const_mul k).sinh.tendsto_slope_zero_right
      simpa [smul_eq_mul,div_eq_inv_mul] using h
    have rate := ((sl a).div (sl b) bp.ne').sqrt.comp at0
    have target : sqrt (a/b)=1/sqrt (q-1) := by
      rw [show a/b=1/(q-1) by dsimp [a,b]; field_simp,one_div,sqrt_inv,one_div]
    rw [target] at rate; apply rate.congr'
    filter_upwards [at0.eventually self_mem_nhdsWithin] with p hp
    change sqrt ((sinh (a*u p)/u p)/(sinh (b*u p)/u p))=sqrt (sinh (a*u p)/sinh (b*u p))
    rw [div_div_div_cancel_right₀ (show u p≠0 from hp.ne')]
  · have w0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have c : ContinuousAt w 0 := by dsimp [w]; fun_prop (disch := norm_num)
      convert c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) using 2; simp [w]
    have power (k : ℝ) (kp : 0<k) : Tendsto (fun p => (w p)^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa [Function.comp_def,zero_rpow kp.ne'] using
        (continuousAt_rpow_const 0 k (.inr kp.le)).tendsto.comp w0
    let V p := (1-(w p)^(2*a))/(1-(w p)^(2*b))
    have v1 : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 1) := by
      have H : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 ((1-0)/(1-0))) :=
        (tendsto_const_nhds.sub (power (2*a) (by positivity))).div
          (tendsto_const_nhds.sub (power (2*b) (by positivity))) (by norm_num)
      simpa using H
    have cont : ContinuousAt (fun p : ℝ => (1-p)^(-d)) 0 := by fun_prop (disch := norm_num)
    have fin := (cont.continuousWithinAt (s := Ioi (0:ℝ))).tendsto.mul v1.sqrt
    simp only [sub_zero,one_rpow,sqrt_one,mul_one] at fin; apply fin.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds] with p pl ph
    have ⟨wp,wl⟩ := small p ⟨pl,ph⟩; have s : 0<1-p := by linarith
    change _=sqrt (sinh (a*(-log (w p)))/sinh (b*(-log (w p))))/p^d
    rw [sinhLog wp,sinhLog wp]
    have ratio : (1-w p^(2*a))/(2*w p^a)/((1-w p^(2*b))/(2*w p^b))=(w p)^(2*d)*V p := by
      rw [show 2*d=b-a by dsimp [b,d]; ring,rpow_sub wp b a]; dsimp only [V]
      generalize w p ^ (2*a)=x; generalize w p ^ (2*b)=y
      generalize w p ^ a=A; generalize w p ^ b=B
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
    have root : sqrt ((w p)^(2*d))=(w p)^d := by
      rw [mul_comm (2:ℝ) d,rpow_mul wp.le,rpow_two,sqrt_sq (rpow_nonneg wp.le _)]
    rw [ratio,sqrt_mul (rpow_nonneg wp.le _),root]; dsimp only [w]
    rw [div_rpow (show 0≤p from pl.le) s.le,rpow_neg s.le]
    field_simp [ne_of_gt (rpow_pos_of_pos (show 0<p from pl) d)]

end MathlibExt.Complexity
