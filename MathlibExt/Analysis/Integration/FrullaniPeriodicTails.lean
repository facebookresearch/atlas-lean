/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith

/-! # Frullani integrals with log-periodic tails -/

public section

open Set Real Filter Function MeasureTheory intervalIntegral
open scoped Topology

namespace Frullani

private noncomputable abbrev win (F : ℝ → ℝ) (h t : ℝ) := ∫ x in t..t + h, F x

private noncomputable abbrev cut (f : ℝ → ℝ) (h u v : ℝ) :=
  ∫ x in exp u..exp v, (f x - f (exp h * x)) / x

private lemma split_windows {f : ℝ → ℝ} (hf : Continuous (f ∘ exp)) (h u v : ℝ) :
    cut f h u v = win (f ∘ exp) h u - win (f ∘ exp) h v := by
  let F := f ∘ exp
  have hp : ∀ x ∈ uIcc (exp u) (exp v), 0 < x := fun x hx =>
    (lt_min (exp_pos _) (exp_pos _)).trans_le hx.1
  have hg : Continuous (fun t => F t - F (t + h)) := hf.sub (hf.comp (continuous_id.add_const h))
  have e := integral_comp_mul_deriv (a := exp u) (b := exp v) (g := fun t => F t - F (t + h))
    (fun x hx => hasDerivAt_log (hp x hx).ne') (continuousOn_inv₀.mono fun x hx => (hp x hx).ne') hg
  rw [log_exp, log_exp] at e
  calc cut f h u v = ∫ x in exp u..exp v, ((fun t => F t - F (t+h)) ∘ log) x * x⁻¹ := by
         apply integral_congr; intro x hx
         simp [F, exp_add, exp_log (hp x hx), div_eq_mul_inv, mul_comm]
       _ = _ := e
       _ = _ := by
         have hi : IntervalIntegrable (fun x => F (x + h)) volume u v :=
           (hf.comp (continuous_id.add_const h)).intervalIntegrable ..
         rw [integral_sub (f := F) (hf.intervalIntegrable ..) hi, integral_comp_add_right]
         exact integral_interval_sub_interval_comm (hf.intervalIntegrable ..)
           (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)

private lemma win_error {F P : ℝ → ℝ} (hf : Continuous F) (hp : Continuous P) {h : ℝ}
    (hh : 0 < h) (l : Filter ℝ) (H : ∀ e > 0, ∀ᶠ t in l, ∀ x ∈ Icc t (t + h), |F x - P x| < e) :
    Tendsto (fun t => win F h t - win P h t) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [H (ε / (h+1)) (div_pos hε (by linarith))] with t ht
  rw [Real.dist_eq, sub_zero, win, win, ← integral_sub (hf.intervalIntegrable ..)
    (hp.intervalIntegrable ..)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t+h)
    (f := fun x => F x - P x) (C := ε / (h+1)) (fun x hx =>
      (ht x (by simpa [uIcc_of_le (show t ≤ t+h by linarith)] using uIoc_subset_uIcc hx)).le)
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh] at hb
  exact hb.trans_lt (by have he := div_mul_cancel₀ ε (show h+1 ≠ 0 by linarith)
                        nlinarith [div_pos hε (show 0 < h+1 by linarith)])

private lemma tail_errors {F P Q : ℝ → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hq : Continuous Q) {h : ℝ} (hh : 0 < h)
    (hP : Tendsto (fun t => F t - P t) atBot (𝓝 0))
    (hQ : Tendsto (fun t => F t - Q t) atTop (𝓝 0)) :
    Tendsto (fun t => win F h t - win P h t) atBot (𝓝 0) ∧
      Tendsto (fun t => win F h t - win Q h t) atTop (𝓝 0) := by
  constructor
  · apply win_error hf hp hh; intro e he
    obtain ⟨N,hN⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hP e he)
    exact eventually_atBot.mpr ⟨N-h, fun t ht x hx => by
      simpa [Real.dist_eq] using hN x (show x ≤ N by linarith [hx.2])⟩
  · apply win_error hf hq hh; intro e he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hQ e he)
    exact eventually_atTop.mpr ⟨N, fun t ht x hx => by
      simpa [Real.dist_eq] using hN x (ht.trans hx.1)⟩

private lemma periodic_win {P : ℝ → ℝ} {T : ℝ} (hp : Periodic P T) (h : ℝ) :
    Periodic (win P h) T := by
  intro t; unfold win; rw [show t+T+h = t+h+T by ring, ← integral_comp_add_right, hp.funext]

private lemma period_of_const_win {P : ℝ → ℝ} (hp : Continuous P) {h : ℝ}
    (hw : ∀ t, win P h t = win P h 0) : Periodic P h := by
  let A (t : ℝ) := ∫ x in (0 : ℝ)..t, P x
  have hA (t : ℝ) : HasDerivAt A (P t) t := (hp.integral_hasStrictDerivAt 0 t).hasDerivAt
  have e : (fun t => A (t+h) - A t) = fun _ => win P h 0 := by
    funext t; rw [← hw t]; apply sub_eq_iff_eq_add.mpr
    exact (integral_add_adjacent_intervals (hp.intervalIntegrable 0 t)
      (hp.intervalIntegrable t (t+h))).symm.trans (add_comm ..)
  intro t
  have hd := (((hA (t+h)).comp t ((hasDerivAt_id' t).add_const h)).sub (hA t)).deriv
  change deriv (fun t => A (t+h) - A t) t = _ at hd
  apply sub_eq_zero.mp
  simpa [e] using hd.symm

private lemma phase_paths (x y T U : ℝ) (hT : 0 < T) (hU : 0 < U) :
    Tendsto (fun n : ℕ => (x - n*T, y + n*U)) atTop (atBot ×ˢ atTop) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  have hu : Tendsto (fun n : ℕ => (n : ℝ)*U) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hU
  apply Tendsto.prodMk
  · rw [tendsto_atBot]; intro b
    filter_upwards [ht.eventually_ge_atTop (x-b)] with n hn; linarith
  · rw [tendsto_atTop]; intro b
    filter_upwards [hu.eventually_ge_atTop (b-y)] with n hn; linarith

/-- **Phase limits for a Frullani integral with log-periodic tails.** Suppose $f$ is continuous on
$(0,\infty)$, $P,Q$ are continuous real functions with positive periods $T,U$, and
$f(e^t)-P(t)\to0$ as $t\to-\infty$ while $f(e^t)-Q(t)\to0$ as $t\to+\infty$. For $h>0$
and phases $u,v$, truncate $\int (f(x)-f(e^h x))\,dx/x$ at $e^{u-nT}$ and $e^{v+nU}$.
As $n\to\infty$ the integral tends to $\int_u^{u+h}P(t)\,dt-\int_v^{v+h}Q(t)\,dt$.

Source: proved here. -/
theorem tendsto_log_periodic_phases {f P Q : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hp : Continuous P) (hq : Continuous Q) {T U h : ℝ} (hT : 0 < T) (hU : 0 < U)
    (pT : Periodic P T) (qU : Periodic Q U) (hh : 0 < h)
    (hP : Tendsto (fun t => f (exp t) - P t) atBot (𝓝 0))
    (hQ : Tendsto (fun t => f (exp t) - Q t) atTop (𝓝 0)) (u v : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in exp (u - n*T)..exp (v + n*U), (f x - f (exp h * x)) / x)
      atTop (𝓝 ((∫ t in u..u+h, P t) - ∫ t in v..v+h, Q t)) := by
  have hc := hf.comp_continuous continuous_exp (fun t => exp_pos t)
  obtain ⟨he₁,he₂⟩ := tail_errors hc hp hq hh hP hQ
  have hs := phase_paths u v T U hT hU
  have e₁ (n : ℕ) : win P h (u - n*T) = win P h u := by
    simpa [sub_eq_add_neg] using ((periodic_win pT h).nat_mul n).neg u
  have e₂ (n : ℕ) : win Q h (v + n*U) = win Q h v := (periodic_win qU h).nat_mul n v
  have H := ((he₁.comp (tendsto_fst.comp hs)).add (tendsto_const_nhds (x := win P h u))).sub
    ((he₂.comp (tendsto_snd.comp hs)).add (tendsto_const_nhds (x := win Q h v)))
  simpa [Function.comp_def, e₁, e₂, split_windows hc] using H

/-- **Convergence criterion for Frullani integrals with log-periodic tails.** Let $f$ be continuous
on $(0,\infty)$ and let $P,Q$ be continuous real functions, each with a positive period.
Suppose $f(e^t)-P(t)\to0$ at $-\infty$ and $f(e^t)-Q(t)\to0$ at $+\infty$. For $h>0$,
$\int_\varepsilon^R(f(x)-f(e^h x))\,dx/x$ tends to $L$ as $\varepsilon\to0^+$ and
$R\to\infty$ independently if and only if $h$ is a period of both $P$ and $Q$ and
$L=\int_0^h P(t)\,dt-\int_0^h Q(t)\,dt$.

Source: proved here. -/
theorem tendsto_log_periodic_iff {f P Q : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hp : Continuous P) (hq : Continuous Q) {T U h L : ℝ} (hT : 0 < T) (hU : 0 < U)
    (pT : Periodic P T) (qU : Periodic Q U) (hh : 0 < h)
    (hP : Tendsto (fun t => f (exp t) - P t) atBot (𝓝 0))
    (hQ : Tendsto (fun t => f (exp t) - Q t) atTop (𝓝 0)) :
    Tendsto (fun b : ℝ × ℝ => ∫ x in b.1..b.2, (f x - f (exp h * x)) / x)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 L) ↔
      Periodic P h ∧ Periodic Q h ∧ L = (∫ t in 0..h, P t) - ∫ t in 0..h, Q t := by
  constructor
  · intro H
    have E (u v : ℝ) : L = win P h u - win Q h v := by
      have hs := phase_paths u v T U hT hU
      have he := (tendsto_exp_atBot_nhdsGT.comp (tendsto_fst.comp hs)).prodMk
        (tendsto_exp_atTop.comp (tendsto_snd.comp hs))
      exact tendsto_nhds_unique (H.comp he)
        (tendsto_log_periodic_phases hf hp hq hT hU pT qU hh hP hQ u v)
    exact ⟨period_of_const_win hp (fun u => by linarith [E u 0, E 0 0]),
      period_of_const_win hq (fun v => by linarith [E 0 v, E 0 0]), by simpa [win] using E 0 0⟩
  · rintro ⟨p, q, rfl⟩
    have hc := hf.comp_continuous continuous_exp (fun t => exp_pos t)
    obtain ⟨e₁,e₂⟩ := tail_errors hc hp hq hh hP hQ
    have wP (t : ℝ) : win P h t = ∫ x in 0..h, P x := by
      simpa only [zero_add] using p.intervalIntegral_add_eq t 0
    have wQ (t : ℝ) : win Q h t = ∫ x in 0..h, Q x := by
      simpa only [zero_add] using q.intervalIntegral_add_eq t 0
    have A := (e₁.add (tendsto_const_nhds (x := ∫ x in 0..h, P x))).comp
      (tendsto_log_nhdsGT_zero.comp (tendsto_fst (g := (atTop : Filter ℝ))))
    have B := (e₂.add (tendsto_const_nhds (x := ∫ x in 0..h, Q x))).comp
      (tendsto_log_atTop.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ))))
    have H : Tendsto (fun b : ℝ × ℝ => cut f h (log b.1) (log b.2))
        ((𝓝[>] 0) ×ˢ atTop) (𝓝 ((∫ x in 0..h, P x) - ∫ x in 0..h, Q x)) := by
      simpa [Function.comp_def, split_windows hc, wP, wQ] using A.sub B
    apply H.congr'
    have hpos : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
    filter_upwards [hpos.prod_mk (eventually_gt_atTop (0 : ℝ))] with b hb
    simp only [cut, exp_log hb.1, exp_log hb.2]

end Frullani
