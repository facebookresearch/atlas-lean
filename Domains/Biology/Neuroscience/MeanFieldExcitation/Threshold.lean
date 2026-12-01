/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.OmegaLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Threshold for a deterministic mean-field excitation map

With mean connectivity `z > 0` and response probability `0 < p < 1`, the model replaces the
number of excited neighbors by `z * q`, where `q ∈ [0,1]` is the current excited fraction.
This gives a scalar recurrence in discrete time, not the expectation of a nonlinear function
of a random neighbor count. The multiplier at the silent state determines whether every
positive initial fraction tends to silence or to a common positive equilibrium.

Source: I. Tyukin et al., *Simple model of complex dynamics of activity patterns in developing
networks of neuronal cultures*, PLOS ONE 14 (2019), equations (2)–(3), Proposition 1 and its
appendix proof. <https://doi.org/10.1371/journal.pone.0218304>
-/

namespace Domains.Biology.Neuroscience.MeanFieldExcitation

open Set Filter Function Real
open scoped Topology

/-- For real connectivity `z` and response parameter `p`, the gain is `−z log(1 − p)`.
It is positive in the mean-field model, where `z > 0` and `0 < p < 1`. -/
@[expose] public noncomputable def gain (z p : ℝ) : ℝ := -z * log (1 - p)

/-- At real gain `C` and state `q`, one update is `step C q = 1 − exp(−Cq)`. With
`C > 0` and an excited fraction `q ∈ [0,1]`, this gives the next mean-field fraction. -/
@[expose] public noncomputable def step (C q : ℝ) : ℝ := 1 - exp (-C * q)

/-- For real `z` and `q` and any `p < 1`, putting `C = −z log(1 − p)` gives
`step C q = 1 − exp(−Cq) = 1 − (1 − p)^(zq)`. The model in equation (2) uses `z > 0`,
`0 < p < 1`, and `q ∈ [0,1]`. -/
public theorem step_gain (z q : ℝ) {p : ℝ} (hp : p < 1) :
    step (gain z p) q = 1 - (1 - p) ^ (z * q) := by
  rw [step, gain, rpow_def_of_pos (sub_pos.mpr hp)]
  congr 2
  ring

/-- Positive connectivity and an interior response probability give positive gain. -/
public theorem gain_pos {z p : ℝ} (hz : 0 < z) (hp : p ∈ Ioo 0 1) : 0 < gain z p := by
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hz)
    (log_neg (by linarith [hp.2]) (by linarith [hp.1]))

/-- The silent state is fixed for every real gain. -/
@[simp] public theorem step_zero (C : ℝ) : step C 0 = 0 := by simp [step]

private theorem step_lt_one (C q : ℝ) : step C q < 1 := sub_lt_self _ (exp_pos _)

private theorem step_strictMono {C : ℝ} (hC : 0 < C) : StrictMono (step C) := by
  intro x y hxy
  exact sub_lt_sub_left (exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hC))) _

/-- At positive gain every forward iterate preserves the interval of feasible fractions. -/
public theorem iterate_mem {C q : ℝ} (hC : 0 < C) (hq : q ∈ Icc 0 1) (n : ℕ) :
    (step C)^[n] q ∈ Icc 0 1 := by
  have hm : MapsTo (step C) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨(step_zero C) ▸ (step_strictMono hC).monotone hx.1, (step_lt_one C x).le⟩
  exact hm.iterate n hq

/-- At positive gain each orbit is nondecreasing or nonincreasing according to its first step. -/
public theorem monotone_or_antitone {C : ℝ} (hC : 0 < C) (q : ℝ) :
    Monotone (fun n => (step C)^[n] q) ∨ Antitone (fun n => (step C)^[n] q) :=
  (le_total q (step C q)).imp ((step_strictMono hC).monotone.monotone_iterate_of_le_map)
    ((step_strictMono hC).monotone.antitone_iterate_of_map_le)

/-- Each feasible initial fraction at positive gain converges to a fixed fraction in `[0,1]`. -/
public theorem exists_fixed_limit {C q : ℝ} (hC : 0 < C) (hq : q ∈ Icc 0 1) :
    ∃ r ∈ Icc (0 : ℝ) 1, IsFixedPt (step C) r ∧ Tendsto (fun n => (step C)^[n] q) atTop (𝓝 r) := by
  have hc : Continuous (step C) :=
    continuous_const.sub (continuous_exp.comp (continuous_const.mul continuous_id))
  have hm := iterate_mem hC hq
  suffices ∃ r, Tendsto (fun n => (step C)^[n] q) atTop (𝓝 r) by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, isClosed_Icc.mem_of_tendsto hr (.of_forall hm),
      isFixedPt_of_tendsto_iterate hr hc.continuousAt, hr⟩
  rcases monotone_or_antitone hC q with h | h
  · refine ⟨_, tendsto_atTop_ciSup h ⟨1, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact (hm n).2
  · refine ⟨_, tendsto_atTop_ciInf h ⟨0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact (hm n).1

/-- Every feasible initial fraction at positive gain has a singleton ω-limit set, consisting
of a fixed point. This describes orbit limits, not arbitrary invariant attracting sets. -/
public theorem omegaLimit_singleton {C q : ℝ} (hC : 0 < C) (hq : q ∈ Icc 0 1) :
    ∃ r ∈ Icc (0 : ℝ) 1, IsFixedPt (step C) r ∧
      omegaLimit atTop (fun n : ℕ => (step C)^[n]) {q} = {r} := by
  obtain ⟨r, hr, hf, ht⟩ := exists_fixed_limit hC hq
  refine ⟨r, hr, hf, Set.ext fun y => ?_⟩
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
  exact ⟨fun h => eq_of_nhds_neBot (ClusterPt.mono h ht).neBot, fun e => e ▸ ht.mapClusterPt⟩

/-- For a positive gain and a nonzero period, periodicity implies the state is already fixed. -/
public theorem fixed_of_periodic {C q : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n)
    (hp : IsPeriodicPt (step C) n q) : IsFixedPt (step C) q := by
  rcases monotone_or_antitone hC q with h | h
  · exact le_antisymm ((h (show 1 ≤ n from hn)).trans_eq hp.eq) (h (Nat.zero_le 1))
  · exact le_antisymm (h (Nat.zero_le 1)) (hp.eq.symm.trans_le (h (show 1 ≤ n from hn)))

/-- For `0 < C ≤ 1`, zero is the only nonnegative fixed point and attracts every feasible orbit,
including at the equality threshold. -/
public theorem silent_regime {C : ℝ} (hC : 0 < C) (hc : C ≤ 1) :
    (∀ r : ℝ, 0 ≤ r → IsFixedPt (step C) r → r = 0) ∧
      ∀ q ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (step C)^[n] q) atTop (𝓝 0) := by
  have onlyZero : ∀ r : ℝ, 0 ≤ r → IsFixedPt (step C) r → r = 0 := by
    intro r hr hf
    by_contra hn
    have h := add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr hC.ne') hn)
    change 1 - exp (-C * r) = r at hf
    nlinarith [mul_le_mul_of_nonneg_right hc hr]
  refine ⟨onlyZero, fun q hq => ?_⟩
  obtain ⟨r, hr, hf, ht⟩ := exists_fixed_limit hC hq
  simpa only [onlyZero r hr.1 hf] using ht

/-- At nonnegative gain each iterate from a real `q` is bounded above by `C^n q`. For a
feasible fraction `q ∈ [0,1]` and `0 ≤ C < 1`, this gives geometric extinction. -/
public theorem iterate_le_gain_pow {C q : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    (step C)^[n] q ≤ C ^ n * q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ']
    have h := add_one_le_exp (-C * (step C)^[n] q)
    change 1 - exp (-C * (step C)^[n] q) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ih hC]

private theorem rational_lower {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ step 1 x := by
  have h : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  have hd : 0 < 1 + x := by linarith
  have hi := (inv_le_inv₀ (exp_pos x) hd).2 h
  rw [step, neg_one_mul, exp_neg]
  apply (div_le_iff₀ hd).2
  nlinarith [mul_le_mul_of_nonneg_right hi hd.le, inv_mul_cancel₀ hd.ne']

/-- With critical gain and `q ≥ 0`, the `n`th iterate is at least `q/(1+nq)`;
positive critical trajectories therefore do not decay geometrically. -/
public theorem critical_lower {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    q / (1 + n * q) ≤ (step 1)^[n] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have hd : 0 < 1 + (n : ℝ) * q := by positivity
    have ht : 0 ≤ q / (1 + (n : ℝ) * q) := div_nonneg hq hd.le
    refine le_trans (b := q / (1 + (n : ℝ) * q) / (1 + q / (1 + (n : ℝ) * q))) ?_
      ((rational_lower ht).trans ((step_strictMono one_pos).monotone ih))
    apply le_of_eq
    push_cast
    field_simp
    ring

/-- At gain one, no trajectory starting at a positive fraction admits an eventual upper
bound `A * ρ^n` with a nonnegative geometric rate `ρ < 1`. -/
public theorem critical_not_geometric {q ρ : ℝ} (hq : 0 < q) (hρ : ρ ∈ Ico 0 1) (A : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop, (step 1)^[n] q ≤ A * ρ ^ n := by
  intro h
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2
  have h₂ := tendsto_self_mul_const_pow_of_lt_one hρ.1 hρ.2
  have ht : Tendsto (fun n : ℕ => A * ρ ^ n + (A * q) * (n * ρ ^ n)) atTop (𝓝 0) := by
    simpa using (h₁.const_mul A).add (h₂.const_mul (A * q))
  apply hq.not_ge
  apply ge_of_tendsto ht
  filter_upwards [h] with n hn
  have hd : 0 < 1 + (n : ℝ) * q := by positivity
  have := (div_le_iff₀ hd).1 ((critical_lower hq.le n).trans hn)
  linarith only [this]

private theorem secant_decreases {C x y : ℝ} (hC : 0 < C) (hx : 0 < x) (hxy : x < y) :
    step C y / y < step C x / x := by
  have hy := hx.trans hxy
  have h := strictConvexOn_exp.secant_strict_mono (a := 0) (x := -C * y) (y := -C * x)
    (mem_univ _) (mem_univ _) (mem_univ _) (mul_ne_zero (neg_ne_zero.mpr hC.ne') hy.ne')
    (mul_ne_zero (neg_ne_zero.mpr hC.ne') hx.ne') (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hC))
  simp only [exp_zero, sub_zero] at h
  convert! mul_lt_mul_of_pos_left h hC using 1 <;> unfold step <;> field_simp <;> ring

/-- At positive gain, a positive fixed point separates strict growth below it from strict
decline above it. In particular the silent state repels sufficiently small positive fractions. -/
public theorem drift_at_positive_fixed {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hf : IsFixedPt (step C) r) :
    (∀ x ∈ Ioo 0 r, x < step C x) ∧ ∀ y : ℝ, r < y → step C y < y := by
  have hs : step C r / r = 1 := by rw [hf.eq, div_self hr.ne']
  constructor
  · intro x hx
    exact (one_lt_div hx.1).1 (hs ▸ secant_decreases hC hx.1 hx.2)
  · intro y hy
    exact (div_lt_one₀ (hr.trans hy)).1 (hs ▸ secant_decreases hC hr hy)

private theorem exists_positive_fixed {C : ℝ} (hc : 1 < C) :
    ∃ r ∈ Ioo (0 : ℝ) 1, IsFixedPt (step C) r := by
  have hC := zero_lt_one.trans hc
  let a := 1 - C⁻¹
  have ha : 0 < a := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
  have h₁ : a ≤ 1 := sub_le_self _ (inv_nonneg.mpr hC.le)
  have he : C < exp (C - 1) := by linarith [add_one_lt_exp (sub_ne_zero.mpr hc.ne')]
  have hg : a ≤ step C a := by
    have hd : -C * a = -(C - 1) := by dsimp [a]; field_simp
    rw [step, hd, exp_neg]
    exact sub_le_sub_left ((inv_le_inv₀ (exp_pos _) hC).2 he.le) _
  obtain ⟨r, _, hf, ht⟩ := exists_fixed_limit hC ⟨ha.le, h₁⟩
  have hm := (step_strictMono hC).monotone.monotone_iterate_of_le_map hg
  exact ⟨r, ⟨ha.trans_le (ge_of_tendsto ht (.of_forall fun n => hm (Nat.zero_le n))),
    hf.eq ▸ step_lt_one C r⟩, hf⟩

/-- For `C > 1`, the map `f(q) = 1 − exp(−Cq)` has a fixed point `r ∈ (0,1)`. Every
positive real `s` with `f(s) = s` equals `r`, and for every `q₀ ∈ (0,1]` the iterates
`f^[n](q₀)` converge to `r` as `n → ∞`. -/
public theorem active_regime {C : ℝ} (hc : 1 < C) :
    ∃ r ∈ Ioo (0 : ℝ) 1, IsFixedPt (step C) r ∧
      (∀ s : ℝ, 0 < s → IsFixedPt (step C) s → s = r) ∧
      ∀ q ∈ Ioc (0 : ℝ) 1, Tendsto (fun n => (step C)^[n] q) atTop (𝓝 r) := by
  obtain ⟨r, hr, hf⟩ := exists_positive_fixed hc
  have hC := zero_lt_one.trans hc
  obtain ⟨up, down⟩ := drift_at_positive_fixed hC hr.1 hf
  have unique : ∀ s : ℝ, 0 < s → IsFixedPt (step C) s → s = r := by
    intro s hs h
    rcases lt_trichotomy s r with hsr | he | hrs
    · exact False.elim ((up s ⟨hs, hsr⟩).ne h.eq.symm)
    · exact he
    · exact False.elim ((down s hrs).ne h.eq)
  refine ⟨r, hr, hf, unique, fun q hq => ?_⟩
  obtain ⟨s, _, hs, ht⟩ := exists_fixed_limit hC ⟨hq.1.le, hq.2⟩
  have hpos : 0 < s := by
    by_cases h : q < r
    · have hm := (step_strictMono hC).monotone.monotone_iterate_of_le_map (up q ⟨hq.1, h⟩).le
      exact hq.1.trans_le (ge_of_tendsto ht (.of_forall fun n => hm (Nat.zero_le n)))
    · apply hr.1.trans_le (ge_of_tendsto ht (.of_forall fun n => ?_))
      simpa only [(hf.iterate n).eq] using (step_strictMono hC).monotone.iterate n (le_of_not_gt h)
  simpa only [unique s hpos hs] using ht

/-- Above unit gain, zero has a one-sided repelling neighborhood: every positive feasible
start eventually exceeds the same positive distance from zero. -/
public theorem escape_from_silence {C : ℝ} (hc : 1 < C) : ∃ ε > 0, ∀ q ∈ Ioc (0 : ℝ) 1,
    ∀ᶠ n : ℕ in atTop, ε < (step C)^[n] q := by
  obtain ⟨r, hr, _, _, ht⟩ := active_regime hc
  exact ⟨r / 2, by linarith [hr.1], fun q hq =>
    (ht q hq).eventually_const_lt (by linarith [hr.1])⟩

/-- For every real `C` and `q`, the function `x ↦ 1 − exp(−Cx)` has derivative
`C exp(−Cq)` at `q`. -/
public theorem hasDerivAt_step (C q : ℝ) : HasDerivAt (step C) (C * exp (-C * q)) q := by
  convert! (((hasDerivAt_exp _).comp q ((hasDerivAt_id q).const_mul (-C))).const_sub 1) using 1
  simp only [id_eq]
  ring

/-- At a positive equilibrium of a positive-gain map the derivative is strictly between zero
and one. -/
public theorem slope_at_positive_fixed {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hf : IsFixedPt (step C) r) : deriv (step C) r ∈ Ioo 0 1 := by
  rw [(hasDerivAt_step C r).deriv]
  refine ⟨mul_pos hC (exp_pos _), ?_⟩
  have he := add_one_lt_exp (mul_ne_zero hC.ne' hr.ne')
  have h : exp (-(C * r)) * exp (C * r) = 1 := by rw [← exp_add]; simp
  change 1 - exp (-C * r) = r at hf
  rw [neg_mul] at hf ⊢
  have hs := mul_lt_mul_of_pos_left he (exp_pos (-(C * r)))
  rw [h] at hs
  by_contra! hn
  nlinarith only [hs, hf, mul_le_mul_of_nonneg_right hn hr.le]

/-- A positive fixed fraction at positive gain attracts nearby states at a uniform geometric
rate: error after `n` updates is at most `ρ^n` times initial error, for some `0 < ρ < 1`. -/
public theorem local_geometric_attraction {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hf : IsFixedPt (step C) r) : ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ q : ℝ, |q - r| < δ →
      ∀ n : ℕ, |(step C)^[n] q - r| ≤ ρ ^ n * |q - r| := by
  obtain ⟨hs, ht⟩ := slope_at_positive_fixed hC hr hf
  let d := deriv (step C) r
  obtain ⟨ρ, hdρ, hρ⟩ := exists_between ht
  have hρ₀ := hs.trans hdρ
  have hd : HasDerivAt (step C) d r := (hasDerivAt_step C r).differentiableAt.hasDerivAt
  have hsmall := hd.tendsto_slope.abs.eventually_lt_const (abs_of_pos hs ▸ hdρ : |d| < ρ)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsmall)
  have contract : ∀ {x : ℝ}, |x - r| < δ → |step C x - r| ≤ ρ * |x - r| := by
    intro x hx
    rcases eq_or_ne x r with rfl | hn
    · simp [hf.eq]
    · have hh := hb (Real.dist_eq x r ▸ hx) hn
      rw [slope_def_field, hf.eq, abs_div] at hh
      exact ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).1 hh).le
  refine ⟨ρ, ⟨hρ₀, hρ⟩, δ, hδ, fun q hq n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    apply le_trans (contract (ih.trans_lt (lt_of_le_of_lt ?_ hq)))
      (mul_le_mul_of_nonneg_left ih hρ₀.le)
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hρ₀.le hρ.le)

/-- Increasing the gain strictly increases the positive equilibrium, whenever both maps have
positive equilibria and the larger gain is positive. -/
public theorem fixed_lt_of_gain_lt {C D r s : ℝ} (hD : 0 < D) (hCD : C < D)
    (hr : 0 < r) (hs : 0 < s) (hf : IsFixedPt (step C) r) (hg : IsFixedPt (step D) s) : r < s := by
  have hup : r < step D r := hf.eq.symm.trans_lt (sub_lt_sub_left
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hCD) hr)) 1)
  rcases lt_trichotomy r s with h | rfl | h
  · exact h
  · exact False.elim (hup.ne hg.eq.symm)
  · exact False.elim (hup.asymm ((drift_at_positive_fixed hD hs hg).2 r h))

/-- For a fixed interior response probability, increasing positive connectivity strictly
increases the positive equilibrium whenever both equilibria exist. -/
public theorem fixed_lt_of_connectivity_lt {p z w r s : ℝ} (hp : p ∈ Ioo 0 1) (hz : 0 < z)
    (hzw : z < w) (hr : 0 < r) (hs : 0 < s) (hf : IsFixedPt (step (gain z p)) r)
    (hg : IsFixedPt (step (gain w p)) s) : r < s := by
  have hlog : log (1 - p) < 0 := log_neg (by linarith [hp.2]) (by linarith [hp.1])
  exact fixed_lt_of_gain_lt (gain_pos (hz.trans hzw) hp)
    (mul_lt_mul_of_neg_right (neg_lt_neg hzw) hlog) hr hs hf hg

/-- At fixed positive connectivity, increasing the response probability inside `(0,1)`
strictly increases the positive equilibrium whenever both equilibria exist. -/
public theorem fixed_lt_of_probability_lt {z p t r s : ℝ} (hz : 0 < z) (hp : 0 < p)
    (hpt : p < t) (ht : t < 1) (hr : 0 < r) (hs : 0 < s) (hf : IsFixedPt (step (gain z p)) r)
    (hg : IsFixedPt (step (gain z t)) s) : r < s := by
  have hlog := log_lt_log (sub_pos.mpr ht) (sub_lt_sub_left hpt 1)
  exact fixed_lt_of_gain_lt (gain_pos hz ⟨hp.trans hpt, ht⟩)
    (mul_lt_mul_of_neg_left hlog (neg_lt_zero.mpr hz)) hr hs hf hg

/-- For real `z` and `p < 1`, let `C = −z log(1 − p)`. If `r > 0` is a fixed point
of `q ↦ 1 − exp(−Cq)`, then `(1 − r)^(1/r) = (1 − p)^z`. -/
public theorem fixed_power_identity {z p r : ℝ} (hp : p < 1) (hr : 0 < r)
    (hf : IsFixedPt (step (gain z p)) r) : (1 - r) ^ (1 / r) = (1 - p) ^ z := by
  have he : 1 - r = exp (-(gain z p) * r) := by change 1 - exp _ = r at hf; linarith
  rw [he, ← Real.exp_mul, rpow_def_of_pos (sub_pos.mpr hp)]
  congr 1
  unfold gain
  field_simp

/-- At positive gain the positive equilibrium exceeds `1 - exp (1-C)`, the lower bound
following Proposition 1. -/
public theorem equilibrium_lower_bound {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hf : IsFixedPt (step C) r) : 1 - exp (1 - C) < r := by
  have h := (slope_at_positive_fixed hC hr hf).2
  rw [(hasDerivAt_step C r).deriv] at h
  change 1 - exp (-C * r) = r at hf
  have he : -C * r < 1 - C := by nlinarith [congrArg (C * ·) hf]
  linarith [exp_lt_exp.mpr he]

/-- The critical mean connectivity for a response probability `0 < p < 1` is
`criticalConnectivity p = −1 / log(1 − p)`. The formula defines a real value for every real `p`. -/
@[expose] public noncomputable def criticalConnectivity (p : ℝ) : ℝ := -1 / log (1 - p)

/-- For `0 < p < 1`, put `b = −1 / log(1 − p)` and `C(z) = −z log(1 − p)`. Then
`b > 0`, `C(b) = 1`, and for every real `z`, `1 < C(z)` if and only if `b < z`. -/
public theorem connectivity_threshold {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < criticalConnectivity p ∧ gain (criticalConnectivity p) p = 1 ∧
      ∀ z : ℝ, 1 < gain z p ↔ criticalConnectivity p < z := by
  have hl : log (1 - p) < 0 := log_neg (by linarith [hp.2]) (by linarith [hp.1])
  unfold criticalConnectivity gain
  refine ⟨div_pos_of_neg_of_neg (by norm_num) hl, by field_simp [hl.ne], fun z => ?_⟩
  rw [div_lt_iff_of_neg hl]
  constructor <;> intro h <;> linarith

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2 / 2 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos x)]
  have hpos : 0 ≤ 1 - x + x^2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) hpos
  nlinarith only [h, sq_nonneg (x^2)]

/-- For interior response probability `p` and critical connectivity `b`, the exact inverse
is `p = 1 - exp (-1/b)`. Its reciprocal approximation has absolute error at most `1/(2b²)`. -/
public theorem probability_at_threshold {p : ℝ} (hp : p ∈ Ioo 0 1) :
    let b := criticalConnectivity p
    p = 1 - exp (-(1 / b)) ∧ |p - 1 / b| ≤ 1 / (2 * b ^ 2) := by
  let b := criticalConnectivity p
  have hb : 0 < b := (connectivity_threshold hp).1
  have hl : -(1 / b) = log (1 - p) := by simp [b, criticalConnectivity]; ring
  have he : p = 1 - exp (-(1 / b)) := by rw [hl, exp_log (sub_pos.mpr hp.2)]; ring
  refine ⟨he, ?_⟩
  change |p - 1 / b| ≤ _
  have hlo := add_one_le_exp (-(1 / b))
  have hhi := exp_neg_le_quadratic (show 0 ≤ 1 / b by positivity)
  rw [abs_of_nonpos (by linarith : p - 1 / b ≤ 0)]
  calc
    -(p - 1 / b) ≤ (1 / b)^2 / 2 := by linarith
    _ = 1 / (2 * b^2) := by ring

end Domains.Biology.Neuroscience.MeanFieldExcitation
