/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Set
open scoped Topology

private lemma smallArg {l : Filter ℝ} {f : ℝ → ℝ} (h : Tendsto f l (𝓝 0))
    (pos : ∀ᶠ x in l, 0 < f x) :
    Tendsto (fun x => sinh (f x)/f x) l (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one (pos.mono fun _ hx => hx.ne')).mp
    (Real.isEquivalent_sinh.comp_tendsto h)

/-- **The sharp biased two-point rate has distinct fair, rare and large-exponent limits.**
Let $u>0$ be log odds, $a=1/q$ with $q>2$, $b=1-a$, and $l(u)=1/(1+e^u)$ the smaller
mass. Write $R(u,q)=\sqrt{\sinh(au)/\sinh(bu)}$. With $q$ fixed, this tends to
$1/\sqrt{q-1}$ as $u$ decreases to zero and is asymptotic to $l(u)^{1/2-1/q}$ at infinity.
With $u$ fixed, $\sqrt q R(u,q)$ tends to $\sqrt{u/\sinh u}$. Finally $u/\sinh u$ is
asymptotic to $2l(u)u$ as $u$ increases. These are separate parameter limits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.18(b), p. 317, which asks for four asymptotics of the
discrete-alphabet hypercontractive rate. The limits at zero and infinite log odds and at
infinite exponent, plus the rare-atom scale of the large-exponent prefactor, are proved here in
the log-odds parametrization; the hypercontractive inequality is not reproved. The source
states the fourth asymptotic in square-root form, with $\log(1/l(u))$ in place of $u$. Since
$\log(1/l(u))=u+\log(1+e^{-u})$, the ratio $\log(1/l(u))/u$ tends to one, and $u/\sinh u$ and
$2l(u)u$ are both positive for $u>0$, so taking square roots turns the fourth limit here into
that form. -/
theorem biased_noise_rate_limits :
    let R := fun (u q : ℝ) => sqrt (sinh (u/q)/sinh ((1-1/q)*u))
    let l := fun u : ℝ => 1/(1+exp u)
    (∀ q>2, Tendsto (fun u => R u q) (𝓝[>] 0) (𝓝 (1/sqrt (q-1))) ∧
      Tendsto (fun u => R u q/(l u)^(1/2-1/q)) atTop (𝓝 1)) ∧
      (∀ u>0, Tendsto (fun q => sqrt q*R u q) atTop (𝓝 (sqrt (u/sinh u)))) ∧
      Tendsto (fun u => (u/sinh u)/(2*l u*u)) atTop (𝓝 1) := by
  intro R l
  have asym (c : ℝ) (cp : 0<c) : Tendsto (fun u : ℝ => 1-exp (-2*c*u)) atTop (𝓝 1) := by
    have t := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2*c<0))
    simpa using (t.const_sub 1)
  have form c u : sinh (c*u)=exp (c*u)*(1-exp (-2*c*u))/2 := by
    rw [sinh_eq,mul_sub,mul_one,← exp_add]; congr 2; ring
  constructor
  · intro q hq; let a := 1/q; let b := 1-a; have qp : 0<q := by linarith
    have ap : 0<a := one_div_pos.mpr qp
    have bp : 0<b := by dsimp [b,a]; rw [sub_pos,div_lt_one qp]; linarith
    have eq u : u/q=a*u := by dsimp [a]; ring
    constructor
    · have zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have scaled (c : ℝ) (cp : 0<c) := smallArg (f := fun x => c*x)
        (by simpa only [mul_zero] using zero.const_mul c)
        ((show ∀ᶠ x in 𝓝[>] (0:ℝ),0<x from self_mem_nhdsWithin).mono fun _ hx => mul_pos cp hx)
      have h := (((scaled a ap).div (scaled b bp) one_ne_zero).mul_const (a/b)).sqrt
      have rat : a/b=1/(q-1) := by dsimp [a,b]; field_simp
      simp only [div_one,one_mul,rat,sqrt_div zero_le_one,sqrt_one] at h
      apply h.congr'; filter_upwards [self_mem_nhdsWithin] with u hu
      change sqrt ((sinh (a*u)/(a*u))/(sinh (b*u)/(b*u))*(1/(q-1)))=R u q
      rw [← rat]; dsimp only [R]; rw [eq]; congr 1
      change _=sinh (a*u)/sinh (b*u); have uu : 0<u := hu
      field_simp [ap.ne',bp.ne',uu.ne',(sinh_pos_iff.mpr (mul_pos bp uu)).ne']
    · let d := 1/2-a
      have h := ((asym a ap).div (asym b bp) one_ne_zero).sqrt
      have t : Tendsto (fun u : ℝ => (1+exp (-u))^d) atTop (𝓝 1) := by
        have z := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add 1
        simpa using z.rpow_const (p := d) (Or.inl (by norm_num))
      have lim := h.mul t; norm_num only [div_one,sqrt_one,one_mul] at lim
      apply lim.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
      dsimp only [R,l]; rw [eq,form a,form b]
      have z : (1/(1+exp u):ℝ)^d=exp (-u*d)/(1+exp (-u))^d := by
        rw [exp_mul,← div_rpow (by positivity) (by positivity)]; congr 1
        rw [exp_neg]; field_simp; ring
      rw [z]; have e : exp (a*u)/exp (b*u)=exp (-u*d)^2 := by
        rw [← exp_sub,← exp_nat_mul]; congr 1; dsimp [b,d]; ring
      have nn : 1-exp (-2*b*u)≠0 :=
        (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos bp hu]))).ne'
      simp only [Pi.div_apply]
      rw [show exp (a*u)*(1-exp (-2*a*u))/2/(exp (b*u)*(1-exp (-2*b*u))/2)=
        (exp (a*u)/exp (b*u))*((1-exp (-2*a*u))/(1-exp (-2*b*u))) by field_simp [nn],e,
        sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le]; field_simp
  · constructor
    · intro u hu
      have z : Tendsto (fun q : ℝ => u/q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have a := smallArg z ((eventually_gt_atTop (0:ℝ)).mono fun _ h => div_pos hu h)
      have b : Tendsto (fun q : ℝ => (1-1/q)*u) atTop (𝓝 u) := by
        have zz := (tendsto_const_nhds.div_atTop tendsto_id (a := (1:ℝ))).const_sub 1
        simpa using zz.mul_const u
      have sh := continuous_sinh.continuousAt.tendsto.comp b
      have h := ((a.mul_const u).div sh (sinh_pos_iff.mpr hu).ne').sqrt
      simp only [one_mul] at h; apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      dsimp [R]; rw [← sqrt_mul hq.le]; congr 1; field_simp
    · have ev := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add 1
      have h := ev.div (asym 1 zero_lt_one) one_ne_zero
      norm_num only [add_zero,div_one] at h; apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
      change (1+exp (-u))/(1-exp (-2*u))=u/sinh u/(2*l u*u)
      rw [show -2*u=-(u+u) by ring,exp_neg (u+u),exp_add,sinh_eq,exp_neg]
      dsimp only [l]; have e1 := one_lt_exp_iff.mpr hu
      have e2 : exp u*exp u-1≠0 := by nlinarith [sq_nonneg (exp u-1)]
      field_simp [e2,hu.ne']; ring

end MathlibExt.Complexity
