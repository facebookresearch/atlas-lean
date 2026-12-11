/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set

private lemma ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAntiOn (fun u => sinh (a*u) / sinh (b*u)) (Ioi (0:ℝ)) ∧
      ∀ u > 0, a/b * exp ((a-b)*u) ≤ sinh (a*u) / sinh (b*u) := by
  have hb := ha.trans hab
  let W u := a*cosh (a*u)*sinh (b*u)-b*cosh (b*u)*sinh (a*u)
  have ds (c u : ℝ) : HasDerivAt (fun u => sinh (c*u)) (cosh (c*u)*c) u :=
    (hasDerivAt_sinh ..).comp u ((hasDerivAt_id u).const_mul c) |>.congr_deriv (by simp)
  have dc (c u : ℝ) : HasDerivAt (fun u => cosh (c*u)) (sinh (c*u)*c) u :=
    (hasDerivAt_cosh ..).comp u ((hasDerivAt_id u).const_mul c) |>.congr_deriv (by simp)
  have dw u : HasDerivAt W ((a^2-b^2)*sinh (a*u)*sinh (b*u)) u := by
    convert (((dc a u).const_mul a).mul (ds b u)).sub (((dc b u).const_mul b).mul (ds a u)) using 1
    ring
  have dec : StrictAntiOn W (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (dw x).continuousAt.continuousWithinAt)
    intro u hu; rw [interior_Ici] at hu; rw [(dw u).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (by nlinarith only [sq_lt_sq₀ ha.le hb.le |>.mpr hab])
      (sinh_pos_iff.mpr (mul_pos ha hu))) (sinh_pos_iff.mpr (mul_pos hb hu))
  constructor
  · have cont : ContinuousOn (fun u => sinh (a*u)/sinh (b*u)) (Ioi 0) :=
      (by fun_prop : Continuous (fun u : ℝ => sinh (a*u))).continuousOn.div (by fun_prop)
        (fun x hx => (sinh_pos_iff.mpr (mul_pos hb hx)).ne')
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) cont; intro x hx
    rw [isOpen_Ioi.interior_eq] at hx; have ne := (sinh_pos_iff.mpr (mul_pos hb hx)).ne'
    have d := ((ds a x).div (ds b x) ne).deriv
    simp only [Pi.div_def] at d; rw [d]; apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero ne)
    have h := dec (by simp : (0:ℝ)∈Ici 0) hx.le hx
    simpa [W,mul_comm,mul_left_comm,mul_assoc] using h
  · let D u := b*(1-exp (-2*a*u))-a*(1-exp (-2*b*u))
    have de (c u : ℝ) : HasDerivAt (fun u => exp (c*u)) (exp (c*u)*c) u := by
      simpa using ((hasDerivAt_id u).const_mul c).exp
    have dd u : HasDerivAt D (2*a*b*(exp (-2*a*u)-exp (-2*b*u))) u := by
      convert (((de (-2*a) u).const_sub 1).const_mul b).sub
        (((de (-2*b) u).const_sub 1).const_mul a) using 1
      ring
    have inc : MonotoneOn D (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun x _ => (dd x).continuousAt.continuousWithinAt)
        (fun x _ => (dd x).differentiableAt.differentiableWithinAt)
      intro x hx; rw [interior_Ici] at hx
      rw [(dd x).deriv]; apply mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_exp.mpr _))
      nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) hx.le]
    intro u hu; have h := inc (by simp : (0:ℝ) ∈ Ici 0) hu.le hu.le
    have form c : sinh (c*u)=exp (c*u)*(1-exp (-2*c*u))/2 := by
      rw [sinh_eq,mul_sub, ← exp_add]; congr 2 <;> ring_nf
    have ep : 0<1-exp (-2*b*u) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos hb hu]))
    rw [form,form,sub_mul,exp_sub]; simp [D] at h
    field_simp; ring_nf at h ⊢; exact h

/-- **The sharp single-alphabet noise rate increases with the smallest atom.**
For real $q>2$ put $a=1/q$, $b=1-1/q$ and $u=\ln((1-p)/p)$, where $0<p<1/2$.
The square root of $\sinh(au)/\sinh(bu)$ is strictly increasing in $p$. At every such
$p$ it is at least $p^{1/2-1/q}/\sqrt{q-1}$. This compares the explicit rates, not the
norms of any new noise operator.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.18(a,c), p. 317, which asks for monotonicity and a pointwise
power lower bound on the explicit sharp multiplier. Strict monotonicity and the bound are proved
here, not a new sharp hypercontractivity theorem or an endpoint asymptotic. -/
theorem sharp_alphabet_rate_comparison (q : ℝ) (hq : 2 < q) :
    let u := fun p : ℝ => log ((1-p)/p)
    let R := fun p : ℝ => sqrt (sinh (u p/q) / sinh ((1-1/q)*u p))
    StrictMonoOn R (Ioo 0 (1/2)) ∧ ∀ p ∈ Ioo (0:ℝ) (1/2), p^(1/2-1/q)/sqrt (q-1) ≤ R p := by
  intro u R; let a := 1/q; let b := 1-1/q; have qp : 0<q := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have hab : a<b := by
    dsimp [a,b]; have := (div_lt_iff₀ qp).mpr (by linarith : 1<(1/2:ℝ)*q); linarith
  have h := ratio ha hab; have hb := ha.trans hab
  have up {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) : 0<u p :=
    log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
  have r p : R p=sqrt (sinh (a*u p)/sinh (b*u p)) := by dsimp [R,a,b]; rw [one_div_mul_eq_div]
  constructor
  · intro p hp t ht lt; rw [r,r]
    apply sqrt_lt_sqrt (div_nonneg (sinh_pos_iff.mpr (mul_pos ha (up hp))).le
      (sinh_pos_iff.mpr (mul_pos hb (up hp))).le); apply h.1 (up ht) (up hp)
    apply log_lt_log (div_pos (by linarith [ht.2]) ht.1); rw [div_lt_div_iff₀ ht.1 hp.1]; linarith
  · intro p hp; have l := h.2 (u p) (up hp); rw [r]
    have rate : a/b=1/(q-1) := by dsimp [a,b]; field_simp
    have base : a-b= -(2*(1/2-1/q)) := by dsimp [a,b]; ring
    have e : 0<1/2-1/q := by dsimp [a,b] at hab; linarith
    have ub : log p ≤ -u p := by
      dsimp [u]; rw [log_div (by linarith [hp.2]) hp.1.ne']
      linarith [log_nonpos (by linarith [hp.2]) (by linarith [hp.1] : 1-p≤1)]
    have ex : (p^(1/2-1/q))^2 ≤ exp ((a-b)*u p) := by
      rw [rpow_def_of_pos hp.1, ← exp_nat_mul,base]; apply exp_le_exp.mpr; push_cast
      nlinarith only [mul_le_mul_of_nonneg_right ub e.le]
    apply (sq_le_sq₀ (div_nonneg (rpow_nonneg hp.1.le _) (sqrt_nonneg _)) (sqrt_nonneg _)).mp
    rw [div_pow,sq_sqrt (by linarith),sq_sqrt (div_nonneg (sinh_pos_iff.mpr (mul_pos ha (up hp))).le
      (sinh_pos_iff.mpr (mul_pos hb (up hp))).le)]
    rw [rate] at l
    exact (div_le_div_of_nonneg_right ex (by linarith)).trans (by simpa [div_eq_inv_mul] using l)

end MathlibExt.Complexity
