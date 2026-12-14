/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Filter Topology

private theorem ratioRise (a b : ℝ) (pa : 0 < a) (ab : a < b) :
    StrictMonoOn (fun t : ℝ => cosh (b*t)/cosh (a*t)) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact ((continuous_cosh.comp (continuous_const.mul continuous_id)).div
      (continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun _ => (cosh_pos _).ne')).continuousOn
  intro t ht; rw [isOpen_Ioi.interior_eq] at ht
  have dt (x : ℝ) : HasDerivAt (fun t => cosh (x*t)) (sinh (x*t)*x) t := by
    simpa [Function.comp_def] using (hasDerivAt_cosh (x*t)).comp t ((hasDerivAt_id t).const_mul x)
  have h := ((dt b).div (dt a) (cosh_pos _).ne').deriv
  change 0<deriv ((fun t => cosh (b*t))/(fun t => cosh (a*t))) t; rw [h]
  apply div_pos _ (sq_pos_of_pos (cosh_pos _))
  have bt := mul_lt_mul_of_pos_right ab ht
  have sub := sinh_pos_iff.mpr (sub_pos.mpr bt); rw [sinh_sub] at sub
  nlinarith only [mul_pos pa sub,mul_pos (sub_pos.mpr ab)
    (mul_pos (sinh_pos_iff.mpr (mul_pos (pa.trans ab) ht)) (cosh_pos (a*t)))]

/-- **A hidden stopping margin is identifiable from two outcome strata, but resolution decays.**
An iid binary score walk stops on its first lead of magnitude $k=m+2$. Two skill strata
have observed odds of an upper rather than lower finish $\exp(2a),\exp(2b)$, with
$0<a<b$. At any admissible duration these are the same finish odds: reflecting a path
changes exactly $k$ net wins. Hence the single-step log odds divided by two are $a/k$
and $b/k$. Compare upper finishes in two successive duration bins (two more steps),
first within each stratum, then take the weaker-to-stronger ratio of those two ratios.
The unknown path counts cancel: the common path-count multiplier is $c>0$ and one
extra win/loss pair contributes $p(1-p)=1/(4\cosh^2(t))$ at half-log odds $t$.
Stratum sizes and the starting duration are not needed. For fixed finish odds the
remaining reading is strictly decreasing in the integer margin, so at most one margin
fits. Yet it approaches the uninformative ratio one at a precise rate: multiplying the
excess by $k^2$ gives limit $b^2-a^2$. The result concerns finite biases, not tied or
deterministic strata.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent score increments
conditional on the stratum. The stopping-margin uniqueness and its quadratic loss of resolution
are proved here. -/
theorem two_stratum_stopping_margin (a b : ℝ) (pa : 0 < a) (ab : a < b) :
    let k := fun m : ℕ => (m:ℝ)+2; let u := fun m => 1/k m
    let R := fun m => (cosh (b*u m)/cosh (a*u m))^2
    let win := fun t : ℝ => exp t/(2*cosh t); let lose := fun t : ℝ => exp (-t)/(2*cosh t)
    (∀ m (c : ℝ),0<c → (c*win (a*u m)*lose (a*u m))/(c*win (b*u m)*lose (b*u m))=R m) ∧
      StrictAnti R ∧ Tendsto (fun m => (k m)^2*(R m-1)) atTop (𝓝 (b^2-a^2)) := by
  intro k u R win lose
  have pk m : 0<k m := by dsimp only [k]; positivity
  have pu m : 0<u m := one_div_pos.mpr (pk m)
  have shrink : Tendsto u atTop (𝓝 0) := by
    have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def,u,k,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using t
  have unc : Tendsto u atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨shrink,Eventually.of_forall (fun m => (pu m).ne')⟩
  have slope (z : ℝ) : Tendsto (fun m => k m*sinh (z*u m)) atTop (𝓝 z) := by
    have h : HasDerivAt (fun t : ℝ => sinh (z*t)) z 0 := by
      simpa [Function.comp_def] using (hasDerivAt_sinh (z*0)).comp 0
        ((hasDerivAt_id (0:ℝ)).const_mul z)
    simpa [Function.comp_def,smul_eq_mul,u] using h.tendsto_slope_zero.comp unc
  have ct : Tendsto (fun m => cosh (a*u m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cosh.tendsto (a*0)).comp
      ((tendsto_const_nhds (x:=a)).mul shrink)
  refine ⟨?_,?_,?_⟩
  · intro m c pc; have pair t : win t*lose t=1/(4*cosh t^2) := by
      dsimp only [win,lose]; field_simp [(cosh_pos t).ne']; rw [←exp_add]; norm_num
    rw [mul_assoc,mul_assoc,pair,pair]; dsimp only [R]; field_simp [pc.ne',(cosh_pos _).ne']
  · intro m n lt; have s : u n<u m := one_div_lt_one_div_of_lt (pk _)
      (by dsimp [k]; exact_mod_cast Nat.add_lt_add_right lt 2)
    exact pow_lt_pow_left₀ (ratioRise a b pa ab (pu n) (pu m) s)
      (div_nonneg (cosh_pos _).le (cosh_pos _).le) (by decide)
  · have eq m : (k m)^2*(R m-1)=((k m*sinh (b*u m))^2-(k m*sinh (a*u m))^2)/(cosh (a*u m))^2 := by
      dsimp only [R]; rw [div_pow,eq_div_iff (pow_ne_zero 2 (cosh_pos _).ne')]
      field_simp [(cosh_pos (a*u m)).ne']; rw [cosh_sq,cosh_sq]; ring
    have t := (((slope b).pow 2).sub ((slope a).pow 2)).div (ct.pow 2) (by norm_num)
    simp_rw [eq]; simpa [Pi.div_def] using t

end MathlibExt.Probability
