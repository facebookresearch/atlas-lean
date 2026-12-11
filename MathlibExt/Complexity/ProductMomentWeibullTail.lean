/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real

/-- **Optimizing the real moment order gives a two-regime tail bound.**
For $k,\lambda>0$, suppose a nonnegative score has finite weighted $q$-th moment bounded by
$\lambda^k((q-1)/\lambda)^{kq/2}$ for every real $q\ge2$. For threshold $t>0$ put
$u=\lambda t^{2/k}/e$. Replacing $q-1$ by $q$ in Markov's estimate gives an envelope
minimized at $q=\max(2,u)$. For $u\ge2$ the tail is at most $\lambda^k e^{-ku/2}$;
for $u<2$ the minimizing endpoint gives $\lambda^k(2/(eu))^k$. The asserted optimality
concerns this relaxed moment estimate, not the actual distribution.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 10.21, p. 292, gives the product-space moment comparison.
Theorem 10.24, p. 293, gives the resulting tail for low-degree functions, and Exercise 10.33, p.
322, asks for its proof. Starting from the numerical moment hypothesis, the cutoff, optimizing
order for the relaxed estimate, and endpoint regime are proved here; the product-space moment
theorem is not reproved. -/
theorem product_moment_weibull_tail {I : Type*} [Fintype I] (p y : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hy : ∀ i, 0 ≤ y i) (k lam t : ℝ) (hk : 0 < k)
    (hl : 0 < lam) (ht : 0 < t)
    (mom : ∀ q : ℝ, 2 ≤ q → (∑ i,p i*(y i)^q) ≤ lam^k*((q-1)/lam)^(k*q/2)) :
    let u := lam*t^(2/k)/exp 1
    let G := fun q : ℝ => lam^k*exp (k/2*(q*log (q/u)-q))
    let q₀ := max 2 u
    (∑ i,p i*(if t≤y i then 1 else 0)) ≤ G q₀ ∧
      (∀ q : ℝ, 2≤q → G q₀≤G q) ∧
      (2≤u → G q₀=lam^k*exp (-k*u/2)) ∧
      (u≤2 → G q₀=lam^k*(2/(exp 1*u))^k) := by
  classical
  intro u G q₀
  have up : 0<u := by dsimp [u]; positivity
  have gexpr {q : ℝ} (hq : 2≤q) : G q*t^q=lam^k*(q/lam)^(k*q/2) := by
    have qp : 0<q := by linarith
    rw [rpow_def_of_pos ht,rpow_def_of_pos (div_pos qp hl)]
    dsimp only [G]; rw [mul_assoc,← exp_add]
    congr 2; rw [log_div qp.ne' up.ne']; dsimp only [u]
    rw [log_div (by positivity) (exp_pos _).ne',
      log_mul hl.ne' (rpow_pos_of_pos ht _).ne',log_rpow ht,log_exp,log_div qp.ne' hl.ne']
    field_simp; ring
  have maj {q : ℝ} (hq : 2≤q) : (∑ i,p i*(if t≤y i then 1 else 0)) ≤ G q := by
    apply (le_of_mul_le_mul_right (a := t^q) ?_ (rpow_pos_of_pos ht _))
    rw [sum_mul,gexpr hq]
    apply le_trans _ ((mom q hq).trans (mul_le_mul_of_nonneg_left _ (rpow_nonneg hl.le _)))
    · apply sum_le_sum; intro i _; split_ifs with h
      · rw [mul_one]; exact mul_le_mul_of_nonneg_left (rpow_le_rpow ht.le h (by linarith)) (hp i)
      · simp [mul_nonneg (hp i) (rpow_nonneg (hy i) q)]
    · apply rpow_le_rpow (div_nonneg (by linarith) hl.le) _ (by positivity)
      gcongr; linarith
  have supp {a q : ℝ} (ap : 0<a) (qp : 0<q) :
      (q-a)*log (a/u) ≤ (q*log (q/u)-q)-(a*log (a/u)-a) := by
    have z := one_sub_inv_le_log_of_pos (div_pos qp ap)
    rw [log_div qp.ne' ap.ne',inv_div] at z
    have e := (le_div_iff₀ qp).mp (show a/q≥1-(log q-log a) by linarith)
    rw [log_div qp.ne' up.ne',log_div ap.ne' up.ne']; nlinarith
  have lower : 2≤q₀ := le_max_left ..
  refine ⟨maj lower,?_,?_,?_⟩
  · intro q hq; dsimp only [G]; apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hl.le _)
    apply exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : 2≤u
    · rw [show q₀=u from max_eq_right h]; have z := supp up (show 0<q by linarith)
      simp only [div_self up.ne',log_one,mul_zero] at z ⊢; linarith
    · rw [show q₀=2 from max_eq_left (le_of_not_ge h)]
      have z := supp (by norm_num : (0:ℝ)<2) (show 0<q by linarith)
      have pos := log_nonneg ((one_le_div up).mpr (le_of_not_ge h))
      nlinarith only [z,mul_nonneg (sub_nonneg.mpr hq) pos]
  · intro h; dsimp only [G,q₀]
    rw [max_eq_right h,div_self up.ne',log_one,mul_zero,zero_sub]; ring_nf
  · intro h; dsimp only [G,q₀]; rw [max_eq_left h,rpow_def_of_pos (by positivity : 0<2/(exp 1*u))]
    congr 2; rw [log_div (by norm_num) (mul_pos (exp_pos _) up).ne',
      log_mul (exp_pos _).ne' up.ne',log_exp,
      log_div (by norm_num) up.ne']; ring

end MathlibExt.Complexity
