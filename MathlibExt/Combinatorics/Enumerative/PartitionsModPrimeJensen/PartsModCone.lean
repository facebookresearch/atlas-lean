/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`PartitionsJensen/PartsModCone.lean`
(ChironTheCentaur/rh-lab-partitions-jensen, commit 57beb8dbff7b84e125931fe2e53080f325f4f108):
Copyright (c) 2026 Sky (GitHub: ChironTheCentaur). All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
Authors: Sky (GitHub: ChironTheCentaur)
-/

module

public import MathlibExt.Combinatorics.Enumerative.PartitionsModPrimeJensen.EulerMaclaurin
public import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.Count
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# the cone expansion of `log F_{a,p}(e^{−τ})` to every order

`lf z = −log(1 − e^{−z})`, so that `∑_k lf((p k + a) τ)` is a logarithm of `∏_k (1 − e^{−(pk+a)τ})⁻¹`.
On the closed cone `cone = {τ : |Im τ| ≤ Re τ}` (minus `0`) we show, for every `J ≥ 1`,

`∑_k lf((p k + a) τ) = π²/(6 p τ) + (a/p − 1/2) log τ + ∑_{j<J} c_j τ^j + O(‖τ‖^J)`

with existential `c_j` and ONE constant in the `O` for the whole cone (`cone_expansion`).

Route: Euler–Maclaurin to order `N = J + 2` for `x ↦ lf((x+α)w)`;
the end terms and the remainder are controlled by the functions `gk k z = z^k lf^{(k)}(z)` and
`lf z + log z`, which are analytic at `0` after removing `log` (`hh = −log((1−e^{−z})/z)`), bounded
(resp. linearly bounded) away from `0` on the cone by Cauchy estimates, hence "polynomial + O(‖z‖^J)" on
the whole cone (`ConeExp`). The remainder `∫ P_N (t) w^N lf^{(N)}((t+α)w) dt` is then
`∑_j c_j K_j w^j + O(‖w‖^J)` with `K_j = ∫ P_N (t) (t+α)^{j−N} dt`: this is where the uniformity in the
cone comes from (`C_N` of `EMPort.exists_norm_integral_Ioi_periodizedBernoulli_smul_le` depends on `N` only).
-/

@[expose] public section

open Filter Topology Asymptotics Set MeasureTheory Metric Complex
open scoped Nat

namespace MetaMathlibExt.PartitionsModPrimeJensen.PartsModCone

/-! ### The function `lf` and the cone -/

/-- `lf z = −log(1 − e^{−z})`. -/
noncomputable def lf (z : ℂ) : ℂ := -Complex.log (1 - Complex.exp (-z))

/-- The closed cone `|Im z| ≤ Re z`. -/
def cone : Set ℂ := {z | |z.im| ≤ z.re}

theorem one_sub_exp_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (1 - Complex.exp (-z)).re := by
  have h1 : (Complex.exp (-z)).re ≤ ‖Complex.exp (-z)‖ := Complex.re_le_norm _
  have h2 : ‖Complex.exp (-z)‖ < 1 := by
    rw [Complex.norm_exp]; simpa using hz
  simp only [sub_re, one_re]; linarith

theorem one_sub_exp_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : 1 - Complex.exp (-z) ∈ slitPlane :=
  Or.inl (one_sub_exp_re_pos hz)

theorem lf_analyticAt {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ lf z := by
  unfold lf
  have : AnalyticAt ℂ (fun z => 1 - Complex.exp (-z)) z := by fun_prop
  exact (this.clog (one_sub_exp_mem_slitPlane hz)).neg

theorem isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re

theorem lf_differentiableOn : DifferentiableOn ℂ lf {z : ℂ | 0 < z.re} :=
  fun _ hz => (lf_analyticAt hz).differentiableAt.differentiableWithinAt

theorem iter_deriv_lf_analyticAt (k : ℕ) {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ (deriv^[k] lf) z :=
  (lf_analyticAt hz).iterated_deriv k

theorem norm_lf_le {z : ℂ} (hz : Real.log 2 ≤ z.re) : ‖lf z‖ ≤ 3 / 2 * Real.exp (-z.re) := by
  have hn : ‖-Complex.exp (-z)‖ = Real.exp (-z.re) := by rw [norm_neg, Complex.norm_exp]; simp
  have hle : ‖-Complex.exp (-z)‖ ≤ 1 / 2 := by
    rw [hn]
    calc Real.exp (-z.re) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have := Complex.norm_log_one_add_half_le_self hle
  rw [hn] at this
  simpa [lf, sub_eq_add_neg] using this

/-! ### Cauchy estimates for iterated derivatives -/

theorem iter_deriv_succ_apply (k : ℕ) (u : ℂ → ℂ) : deriv^[k + 1] u = deriv (deriv^[k] u) :=
  Function.iterate_succ_apply' deriv k u

/-- Iterated Cauchy estimate: `‖u^{(k)}(z)‖ ≤ M (k/r)^k` if `‖u‖ ≤ M` on `closedBall z r ⊆ U`. -/
theorem norm_iter_deriv_le {u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hu : DifferentiableOn ℂ u U) :
    ∀ (k : ℕ) (z : ℂ) (r M : ℝ), 0 < r → closedBall z r ⊆ U → (∀ ζ ∈ closedBall z r, ‖u ζ‖ ≤ M) →
      ‖deriv^[k] u z‖ ≤ M * ((k : ℝ) / r) ^ k := by
  have han := hu.analyticOnNhd hU
  intro k
  induction k with
  | zero =>
    intro z r M hr _ hM
    simpa using hM z (mem_closedBall_self hr.le)
  | succ k ih =>
    intro z r M hr hsub hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (mem_closedBall_self hr.le))
    set R : ℝ := r / (k + 1) with hR
    have hR0 : 0 < R := by positivity
    have hRr : R ≤ r := div_le_self hr.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have hdiff : DifferentiableOn ℂ (deriv^[k] u) U :=
      fun y hy => ((han.iterated_deriv k) y hy).differentiableAt.differentiableWithinAt
    have hcl : DiffContOnCl ℂ (deriv^[k] u) (ball z R) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z hR0.ne']
      exact hdiff.mono ((closedBall_subset_closedBall hRr).trans hsub)
    rw [iter_deriv_succ_apply]
    have key : ∀ ζ ∈ sphere z R, ‖deriv^[k] u ζ‖ ≤ M * (((k : ℝ) + 1) / r) ^ k := by
      intro ζ hζ
      have hζd : dist ζ z = R := mem_sphere.1 hζ
      have hball : closedBall ζ (r - R) ⊆ closedBall z r := by
        intro y hy
        rw [mem_closedBall] at hy ⊢
        linarith [dist_triangle y ζ z]
      have hrR : 0 < r - R ∨ k = 0 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · exact Or.inr h
        · left
          have : R < r := by
            rw [hR, div_lt_iff₀ (by positivity)]
            have : (1 : ℝ) ≤ k := by exact_mod_cast h
            nlinarith
          linarith
      rcases hrR with hpos | hk0
      · have h1 := ih ζ (r - R) M hpos (hball.trans hsub) (fun y hy => hM y (hball hy))
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM0)
        apply pow_le_pow_left₀ (by positivity)
        have : r - R = r * k / (k + 1) := by rw [hR]; field_simp; ring
        rw [this]
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h]; positivity
        · have hk : (0 : ℝ) < k := by exact_mod_cast h
          rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
          apply le_of_eq; field_simp
      · subst hk0
        simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
        exact hM ζ (hball.trans (closedBall_subset_closedBall le_rfl) (by
          rw [mem_closedBall, dist_self]; linarith))
    have := norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hcl key
    refine this.trans (le_of_eq ?_)
    rw [hR, pow_succ]; push_cast; field_simp

/-! ### Geometry of the cone -/

theorem cone_re_ge {z : ℂ} (hz : z ∈ cone) : 7 / 10 * ‖z‖ ≤ z.re := by
  have hre : 0 ≤ z.re := (abs_nonneg _).trans hz
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : z.im ^ 2 ≤ z.re ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have h3 : (7 / 10 * ‖z‖) ^ 2 ≤ z.re ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hre two_ne_zero).1 h3

theorem cone_re_pos {z : ℂ} (hz : z ∈ cone) (h0 : z ≠ 0) : 0 < z.re :=
  lt_of_lt_of_le (by have := norm_pos_iff.2 h0; positivity) (cone_re_ge hz)

theorem ofReal_mul_mem_cone {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ cone) : (s : ℂ) * z ∈ cone := by
  have hz' : |z.im| ≤ z.re := hz
  show |((s : ℂ) * z).im| ≤ ((s : ℂ) * z).re
  rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left hz' hs

/-- The ball of radius `‖z‖/8` around a point of the cone lies in the wide cone `|Im| ≤ 3 Re`, has real part
`≥ ‖z‖/2`, and norm `≥ ‖z‖/2`. -/
theorem ball_props {z ζ : ℂ} (hz : z ∈ cone) (hζ : ζ ∈ closedBall z (‖z‖ / 8)) :
    |ζ.im| ≤ 3 * ζ.re ∧ ‖z‖ / 2 ≤ ζ.re ∧ ‖z‖ / 2 ≤ ‖ζ‖ := by
  have hd : ‖ζ - z‖ ≤ ‖z‖ / 8 := by rw [← dist_eq_norm]; exact mem_closedBall.1 hζ
  have hre : |ζ.re - z.re| ≤ ‖z‖ / 8 := by
    have := Complex.abs_re_le_norm (ζ - z); simp only [sub_re] at this; linarith
  have him : |ζ.im - z.im| ≤ ‖z‖ / 8 := by
    have := Complex.abs_im_le_norm (ζ - z); simp only [sub_im] at this; linarith
  have h7 := cone_re_ge hz
  have hz' : |z.im| ≤ z.re := hz
  have hre' : ‖z‖ / 2 ≤ ζ.re := by
    have := (abs_le.1 hre).1; nlinarith [norm_nonneg z]
  refine ⟨?_, hre', hre'.trans (Complex.re_le_norm ζ)⟩
  have h1 : |ζ.im| ≤ |z.im| + ‖z‖ / 8 := by
    have := abs_add_le (ζ.im - z.im) z.im; simp only [sub_add_cancel] at this; linarith
  have := (abs_le.1 hre).1
  nlinarith [norm_nonneg z]

/-- `lf` decays like `e^{−Re}` on the wide cone away from `0`. -/
theorem exists_norm_lf_le_wide {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, |ζ.im| ≤ 3 * ζ.re → δ ≤ ‖ζ‖ → ‖lf ζ‖ ≤ C * Real.exp (-ζ.re) := by
  set K : Set ℂ := {ζ | |ζ.im| ≤ 3 * ζ.re ∧ ζ.re ≤ 1 ∧ δ ≤ ‖ζ‖} with hK
  have hKpos : ∀ ζ ∈ K, 0 < ζ.re := by
    intro ζ ⟨h1, _, h3⟩
    by_contra hneg
    rw [not_lt] at hneg
    have him : ζ.im = 0 := by
      have := abs_nonneg ζ.im; exact abs_eq_zero.1 (le_antisymm (by linarith) this)
    have hre : ζ.re = 0 := by have := abs_nonneg ζ.im; linarith
    have : ζ = 0 := Complex.ext hre him
    rw [this, norm_zero] at h3; linarith
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · show IsClosed ({ζ : ℂ | |ζ.im| ≤ 3 * ζ.re} ∩ ({ζ : ℂ | ζ.re ≤ 1} ∩ {ζ : ℂ | δ ≤ ‖ζ‖}))
      refine IsClosed.inter (isClosed_le (f := fun ζ : ℂ => |ζ.im|) (g := fun ζ : ℂ => 3 * ζ.re)
        (by fun_prop) (by fun_prop)) (IsClosed.inter (isClosed_le (f := fun ζ : ℂ => ζ.re)
        (g := fun _ => (1 : ℝ)) (by fun_prop) continuous_const) (isClosed_le (f := fun _ : ℂ => δ)
        (g := fun ζ : ℂ => ‖ζ‖) continuous_const continuous_norm))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset ?_
      intro ζ ⟨h1, h2, _⟩
      rw [mem_closedBall, dist_zero_right]
      have := Complex.norm_le_abs_re_add_abs_im ζ
      have hre : 0 ≤ ζ.re := by have := abs_nonneg ζ.im; linarith
      rw [abs_of_nonneg hre] at this; linarith
  have hcont : ContinuousOn lf K := fun ζ hζ =>
    (lf_analyticAt (hKpos ζ hζ)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨max (M * Real.exp 1) (3 / 2), le_max_of_le_right (by norm_num), fun ζ h1 h3 => ?_⟩
  by_cases hre : ζ.re ≤ 1
  · have hb := hM ζ ⟨h1, hre, h3⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hb
    calc ‖lf ζ‖ ≤ M := hb
      _ ≤ M * Real.exp 1 * Real.exp (-ζ.re) := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right hM0 (Real.one_le_exp (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · rw [not_le] at hre
    have hlog : Real.log 2 ≤ ζ.re := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    exact (norm_lf_le hlog).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- Derivative bounds on the cone away from `0`: `‖lf^{(k)}(z)‖ ≤ C e^{−‖z‖/2} / ‖z‖^k`. -/
theorem exists_norm_iter_deriv_lf_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ cone, δ ≤ ‖z‖ →
      ‖deriv^[k] lf z‖ ≤ C * Real.exp (-(‖z‖ / 2)) / ‖z‖ ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_lf_le_wide (half_pos hδ)
  refine ⟨C * (8 * k) ^ k, by positivity, fun z hz hzδ => ?_⟩
  have hz0 : 0 < ‖z‖ := hδ.trans_le hzδ
  have hr : 0 < ‖z‖ / 8 := by positivity
  have hsub : closedBall z (‖z‖ / 8) ⊆ {w : ℂ | 0 < w.re} := fun ζ hζ => by
    have := (ball_props hz hζ).2.1; show 0 < ζ.re; linarith
  have hbd : ∀ ζ ∈ closedBall z (‖z‖ / 8), ‖lf ζ‖ ≤ C * Real.exp (-(‖z‖ / 2)) := by
    intro ζ hζ
    obtain ⟨h1, h2, h3⟩ := ball_props hz hζ
    refine (hC ζ h1 (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC0)
  have := norm_iter_deriv_le isOpen_re_pos lf_differentiableOn k z _ _ hr hsub hbd
  refine this.trans (le_of_eq ?_)
  rw [div_div_eq_mul_div, mul_comm (k : ℝ) 8, div_pow, mul_div_assoc]
  ring

/-! ### Near `0`: removing the logarithm -/

/-- `E1 z = (1 − e^{−z})/z`, continued by `1` at `0`. -/
noncomputable def E1 : ℂ → ℂ := dslope (fun z => 1 - Complex.exp (-z)) 0

theorem E1_analyticAt_zero : AnalyticAt ℂ E1 0 := by
  have : AnalyticAt ℂ (fun z : ℂ => 1 - Complex.exp (-z)) 0 := by fun_prop
  obtain ⟨p, hp⟩ := this
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

theorem E1_zero : E1 0 = 1 := by
  have h : HasDerivAt (fun z : ℂ => 1 - Complex.exp (-z)) 1 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).neg.cexp).const_sub 1
    simpa using this
  rw [E1, dslope_same, h.deriv]

theorem mul_E1 (z : ℂ) : z * E1 z = 1 - Complex.exp (-z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [E1, dslope_of_ne _ hz, slope_def_field]; field_simp; simp; ring

/-- `hh = −log E1`: analytic at `0`, and `lf = −log + hh` near `0` on the right half-plane. -/
noncomputable def hh (z : ℂ) : ℂ := -Complex.log (E1 z)

theorem hh_analyticAt_zero : AnalyticAt ℂ hh 0 :=
  (E1_analyticAt_zero.clog (by rw [E1_zero]; exact Or.inl one_pos)).neg

theorem exists_ball_E1 : ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) δ, 0 < (E1 z).re ∧ AnalyticAt ℂ E1 z := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (E1 z).re :=
    E1_analyticAt_zero.continuousAt.eventually (isOpen_re_pos.mem_nhds (by simp [E1_zero]))
  exact Metric.eventually_nhds_iff_ball.1 (h1.and E1_analyticAt_zero.eventually_analyticAt)

/-- The radius below which the logarithm can be removed. -/
noncomputable def δ1 : ℝ := exists_ball_E1.choose

theorem δ1_pos : 0 < δ1 := exists_ball_E1.choose_spec.1

theorem E1_props {z : ℂ} (hz : ‖z‖ < δ1) : 0 < (E1 z).re ∧ AnalyticAt ℂ E1 z :=
  exists_ball_E1.choose_spec.2 z (by rw [mem_ball, dist_zero_right]; exact hz)

/-- The open set where `lf = −log + hh`. -/
def V : Set ℂ := {z | 0 < z.re} ∩ ball 0 δ1

theorem isOpen_V : IsOpen V := isOpen_re_pos.inter isOpen_ball

theorem mem_V {z : ℂ} : z ∈ V ↔ 0 < z.re ∧ ‖z‖ < δ1 := by simp [V]

theorem lf_eq_on_V : EqOn lf (fun z => -Complex.log z + hh z) V := by
  intro z hz
  obtain ⟨hre, hδ⟩ := mem_V.1 hz
  obtain ⟨hE, -⟩ := E1_props hδ
  have hz0 : z ≠ 0 := fun h => by simp [h] at hre
  have hE0 : E1 z ≠ 0 := fun h => by simp [h] at hE
  have harg : arg z + arg (E1 z) ∈ Ioc (-Real.pi) Real.pi := by
    have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hE))
    constructor <;> linarith
  simp only [lf, hh, ← mul_E1 z, (log_mul_eq_add_log_iff hz0 hE0).2 harg]
  ring

theorem hh_analyticAt_of_mem_V {z : ℂ} (hz : z ∈ V) : AnalyticAt ℂ hh z := by
  obtain ⟨-, hδ⟩ := mem_V.1 hz
  obtain ⟨hE, han⟩ := E1_props hδ
  exact (han.clog (Or.inl hE)).neg

theorem iter_deriv_inv_mul (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (m + 1) * deriv^[m] (fun z : ℂ => z⁻¹) z = (-1) ^ m * m ! := by
  have := iter_deriv_inv (𝕜 := ℂ) m z
  rw [show (fun z : ℂ => z⁻¹) = Inv.inv from rfl, this,
    show (-1 - (m : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  field_simp

theorem iter_deriv_log_mul (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ (m + 1) * deriv^[m + 1] Complex.log z = (-1) ^ m * m ! := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : EqOn (deriv Complex.log) (fun z : ℂ => z⁻¹) slitPlane :=
    fun y hy => (hasDerivAt_log hy).deriv
  have := (heq.iteratedDeriv_of_isOpen isOpen_slitPlane m) hz
  rw [Function.iterate_succ_apply, ← iteratedDeriv_eq_iterate, this, iteratedDeriv_eq_iterate,
    iter_deriv_inv_mul m hz0]

/-- `gk k z = z^k lf^{(k)}(z)`. -/
noncomputable def gk (k : ℕ) (z : ℂ) : ℂ := z ^ k * deriv^[k] lf z

/-- The analytic continuation of `gk (m+1)` through `0`. -/
noncomputable def ghat (m : ℕ) (z : ℂ) : ℂ := -((-1) ^ m * m !) + z ^ (m + 1) * deriv^[m + 1] hh z

theorem ghat_analyticAt_zero (m : ℕ) : AnalyticAt ℂ (ghat m) 0 := by
  have := hh_analyticAt_zero.iterated_deriv (m + 1)
  unfold ghat; fun_prop

theorem gk_eq_ghat (m : ℕ) {z : ℂ} (hz : z ∈ V) : gk (m + 1) z = ghat m z := by
  obtain ⟨hre, -⟩ := mem_V.1 hz
  have hslit : z ∈ slitPlane := Or.inl hre
  have h1 : deriv^[m + 1] lf z = deriv^[m + 1] (fun z => -Complex.log z + hh z) z := by
    rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
    exact (lf_eq_on_V.iteratedDeriv_of_isOpen isOpen_V (m + 1)) hz
  have h2 : deriv^[m + 1] (fun z => -Complex.log z + hh z) z =
      -deriv^[m + 1] Complex.log z + deriv^[m + 1] hh z := by
    rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate,
      iteratedDeriv_fun_add ((contDiffAt_log hslit).neg) (hh_analyticAt_of_mem_V hz).contDiffAt,
      iteratedDeriv_fun_neg]
  rw [gk, ghat, h1, h2, mul_add, mul_neg, iter_deriv_log_mul m hslit]

/-- `lf + log`, analytic continuation `hh`. -/
noncomputable def u0 (z : ℂ) : ℂ := lf z + Complex.log z

theorem u0_eq_hh {z : ℂ} (hz : z ∈ V) : u0 z = hh z := by
  rw [u0, lf_eq_on_V hz]; ring

/-! ### "Polynomial + `O(‖w‖^J)` on the punctured cone" -/

/-- `G w = ∑_{j<J} c_j w^j + O(‖w‖^J)` with one constant on the whole punctured cone. -/
def ConeExp (J : ℕ) (G : ℂ → ℂ) : Prop :=
  ∃ c : ℕ → ℂ, ∃ C : ℝ, ∀ w ∈ cone, w ≠ 0 → ‖G w - ∑ j ∈ Finset.range J, c j * w ^ j‖ ≤ C * ‖w‖ ^ J

namespace ConeExp

variable {J : ℕ} {G H : ℂ → ℂ}

theorem add (hG : ConeExp J G) (hH : ConeExp J H) : ConeExp J (fun w => G w + H w) := by
  obtain ⟨c, C, hc⟩ := hG
  obtain ⟨d, D, hd⟩ := hH
  refine ⟨fun j => c j + d j, C + D, fun w hw h0 => ?_⟩
  have : G w + H w - ∑ j ∈ Finset.range J, (c j + d j) * w ^ j =
      (G w - ∑ j ∈ Finset.range J, c j * w ^ j) + (H w - ∑ j ∈ Finset.range J, d j * w ^ j) := by
    simp only [add_mul, Finset.sum_add_distrib]; ring
  rw [this, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc w hw h0) (hd w hw h0))

theorem const_mul (a : ℂ) (hG : ConeExp J G) : ConeExp J (fun w => a * G w) := by
  obtain ⟨c, C, hc⟩ := hG
  refine ⟨fun j => a * c j, ‖a‖ * C, fun w hw h0 => ?_⟩
  have : a * G w - ∑ j ∈ Finset.range J, a * c j * w ^ j = a * (G w - ∑ j ∈ Finset.range J, c j * w ^ j) := by
    rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
  rw [this, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc w hw h0) (norm_nonneg a)

theorem neg (hG : ConeExp J G) : ConeExp J (fun w => -G w) := by
  simpa using hG.const_mul (-1)

theorem sub (hG : ConeExp J G) (hH : ConeExp J H) : ConeExp J (fun w => G w - H w) := by
  simpa [sub_eq_add_neg] using hG.add hH.neg

theorem congr (hG : ConeExp J G) (h : ∀ w ∈ cone, w ≠ 0 → G w = H w) : ConeExp J H := by
  obtain ⟨c, C, hc⟩ := hG
  exact ⟨c, C, fun w hw h0 => h w hw h0 ▸ hc w hw h0⟩

theorem poly (d : ℕ → ℂ) : ConeExp J (fun w => ∑ j ∈ Finset.range J, d j * w ^ j) :=
  ⟨d, 0, fun w _ _ => by simp⟩

theorem const (hJ : 1 ≤ J) (a : ℂ) : ConeExp J (fun _ => a) := by
  refine (poly (J := J) (fun j => if j = 0 then a else 0)).congr fun w _ _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
  simp [show 0 < J by omega]

theorem zero : ConeExp J (fun _ => 0) := ⟨0, 0, fun w _ _ => by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {G : ι → ℂ → ℂ} (hG : ∀ i ∈ s, ConeExp J (G i)) :
    ConeExp J (fun w => ∑ i ∈ s, G i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (J := J))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hG i (Finset.mem_insert_self i s)).add (ih fun j hj => hG j (Finset.mem_insert_of_mem hj))

/-- Rescaling by a positive real. -/
theorem comp_mul (hG : ConeExp J G) {s : ℝ} (hs : 0 < s) : ConeExp J (fun w => G ((s : ℂ) * w)) := by
  obtain ⟨c, C, hc⟩ := hG
  refine ⟨fun j => c j * (s : ℂ) ^ j, C * s ^ J, fun w hw h0 => ?_⟩
  have h := hc ((s : ℂ) * w) (ofReal_mul_mem_cone hs.le hw) (mul_ne_zero (by exact_mod_cast hs.ne') h0)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow] at h
  simp only [mul_pow, ← mul_assoc] at h
  linarith

end ConeExp

/-- Taylor at `0` for a function analytic at `0`. -/
theorem taylor_near {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (J : ℕ) :
    ∃ c : ℕ → ℂ, ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ →
      ‖u z - ∑ j ∈ Finset.range J, c j * z ^ j‖ ≤ C * ‖z‖ ^ J := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow J).bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
  refine ⟨fun j => p.coeff j, C, δ, hδ, fun z hz => ?_⟩
  have h := hball z (by rwa [mem_ball, dist_zero_right])
  simp only [zero_add, norm_pow, norm_norm] at h
  convert h using 3
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem pow_le_of_ge {t δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) {j J : ℕ} (hj : j ≤ J) :
    t ^ j ≤ (δ ^ (J - j))⁻¹ * t ^ J := by
  rw [← Nat.add_sub_cancel' hj, pow_add, Nat.add_sub_cancel_left]
  rw [← mul_assoc, mul_comm _ (t ^ j), mul_assoc]
  refine le_mul_of_one_le_right (pow_nonneg (hδ.le.trans ht) _) ?_
  rw [inv_mul_eq_div, one_le_div (pow_pos hδ _)]
  exact pow_le_pow_left₀ hδ.le ht _

/-- Near-`0` Taylor bound + linear growth away from `0` ⇒ `ConeExp J` (`J ≥ 1`). -/
theorem coneExp_of_near_far {u : ℂ → ℂ} {J : ℕ} (hJ : 1 ≤ J) (c : ℕ → ℂ) {C δ B : ℝ} (hδ : 0 < δ)
    (hnear : ∀ z ∈ cone, z ≠ 0 → ‖z‖ < δ → ‖u z - ∑ j ∈ Finset.range J, c j * z ^ j‖ ≤ C * ‖z‖ ^ J)
    (hfar : ∀ z ∈ cone, δ ≤ ‖z‖ → ‖u z‖ ≤ B * (1 + ‖z‖)) : ConeExp J u := by
  set D : ℝ := |B| * (δ ^ J)⁻¹ + |B| * (δ ^ (J - 1))⁻¹ +
    ∑ j ∈ Finset.range J, ‖c j‖ * (δ ^ (J - j))⁻¹ with hD
  refine ⟨c, max C D, fun z hz h0 => ?_⟩
  rcases lt_or_ge ‖z‖ δ with hlt | hge
  · exact (hnear z hz h0 hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have h1 := hfar z hz hge
    have hp0 := pow_le_of_ge hδ hge (Nat.zero_le J)
    have hp1 := pow_le_of_ge hδ hge hJ
    simp only [pow_zero, pow_one, Nat.sub_zero] at hp0 hp1
    have hsum : ‖∑ j ∈ Finset.range J, c j * z ^ j‖ ≤
        ∑ j ∈ Finset.range J, ‖c j‖ * (δ ^ (J - j))⁻¹ * ‖z‖ ^ J := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (pow_le_of_ge hδ hge (Finset.mem_range.1 hj).le) (norm_nonneg _)
    have hB : ‖u z‖ ≤ |B| * (δ ^ J)⁻¹ * ‖z‖ ^ J + |B| * (δ ^ (J - 1))⁻¹ * ‖z‖ ^ J := by
      refine h1.trans ?_
      have : B * (1 + ‖z‖) ≤ |B| * (1 + ‖z‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
      refine this.trans ?_
      rw [mul_add, mul_one, mul_assoc, mul_assoc]
      exact add_le_add (le_mul_of_one_le_right (abs_nonneg B) hp0)
        (mul_le_mul_of_nonneg_left hp1 (abs_nonneg B))
    calc ‖u z - ∑ j ∈ Finset.range J, c j * z ^ j‖
        ≤ ‖u z‖ + ‖∑ j ∈ Finset.range J, c j * z ^ j‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hB hsum
      _ = D * ‖z‖ ^ J := by simp only [hD, add_mul, Finset.sum_mul]

/-- `gk (m+1) = z^{m+1} lf^{(m+1)}(z)` is "polynomial + `O(‖z‖^J)`" on the whole punctured cone. -/
theorem coneExp_gk (m : ℕ) {J : ℕ} (hJ : 1 ≤ J) : ConeExp J (gk (m + 1)) := by
  obtain ⟨c, C, δ, hδ, hT⟩ := taylor_near (ghat_analyticAt_zero m) J
  set δ' := min δ δ1
  have hδ' : 0 < δ' := lt_min hδ δ1_pos
  obtain ⟨B, hB0, hB⟩ := exists_norm_iter_deriv_lf_le (m + 1) hδ'
  refine coneExp_of_near_far hJ c (C := C) hδ' (fun z hz h0 hlt => ?_) (B := B) (fun z hz hge => ?_)
  · have hV : z ∈ V := mem_V.2 ⟨cone_re_pos hz h0, hlt.trans_le (min_le_right _ _)⟩
    rw [gk_eq_ghat m hV]; exact hT z (hlt.trans_le (min_le_left _ _))
  · have hz0 : 0 < ‖z‖ := hδ'.trans_le hge
    have h := hB z hz hge
    rw [gk, norm_mul, norm_pow]
    calc ‖z‖ ^ (m + 1) * ‖deriv^[m + 1] lf z‖
        ≤ ‖z‖ ^ (m + 1) * (B * Real.exp (-(‖z‖ / 2)) / ‖z‖ ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = B * Real.exp (-(‖z‖ / 2)) := by field_simp
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) hB0
      _ ≤ B * (1 + ‖z‖) := mul_le_mul_of_nonneg_left (by linarith) hB0

theorem norm_log_le_of_ge {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ ‖z‖) :
    ‖Complex.log z‖ ≤ ‖z‖ + |Real.log δ| + Real.pi := by
  have hz0 : 0 < ‖z‖ := hδ.trans_le hz
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [log_re, log_im] at h1
  have h2 : |arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
  have h3 : |Real.log ‖z‖| ≤ ‖z‖ + |Real.log δ| := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log hδ hz
      have := neg_abs_le (Real.log δ)
      linarith [norm_nonneg z]
    · have := Real.log_le_self hz0.le
      linarith [abs_nonneg (Real.log δ)]
  linarith

/-- `u0 = lf + log` is "polynomial + `O(‖z‖^J)`" on the whole punctured cone (`J ≥ 1`). -/
theorem coneExp_u0 {J : ℕ} (hJ : 1 ≤ J) : ConeExp J u0 := by
  obtain ⟨c, C, δ, hδ, hT⟩ := taylor_near hh_analyticAt_zero J
  set δ' := min δ δ1
  have hδ' : 0 < δ' := lt_min hδ δ1_pos
  obtain ⟨B, hB0, hB⟩ := exists_norm_iter_deriv_lf_le 0 hδ'
  refine coneExp_of_near_far hJ c (C := C) hδ' (fun z hz h0 hlt => ?_)
    (B := B + |Real.log δ'| + Real.pi + 1) (fun z hz hge => ?_)
  · have hV : z ∈ V := mem_V.2 ⟨cone_re_pos hz h0, hlt.trans_le (min_le_right _ _)⟩
    rw [u0_eq_hh hV]; exact hT z (hlt.trans_le (min_le_left _ _))
  · have h := hB z hz hge
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at h
    have hlf : ‖lf z‖ ≤ B := h.trans (by
      have := Real.exp_le_one_iff.2 (show -(‖z‖ / 2) ≤ 0 by linarith [norm_nonneg z])
      nlinarith)
    have hlog := norm_log_le_of_ge hδ' hge
    have hpi := Real.pi_pos
    calc ‖u0 z‖ ≤ ‖lf z‖ + ‖Complex.log z‖ := norm_add_le _ _
      _ ≤ B + (‖z‖ + |Real.log δ'| + Real.pi) := add_le_add hlf hlog
      _ ≤ (B + |Real.log δ'| + Real.pi + 1) * (1 + ‖z‖) := by
        nlinarith [norm_nonneg z, abs_nonneg (Real.log δ')]

/-! ### Euler–Maclaurin setup for `x ↦ lf((x+α)w)` -/

section EM

variable {w : ℂ}

/-- The `k`-th derivative family: `Fk α w k x = w^k lf^{(k)}((x+α)w)`. -/
noncomputable def Fk (α : ℝ) (w : ℂ) (k : ℕ) (x : ℝ) : ℂ := w ^ k * deriv^[k] lf (((x : ℂ) + α) * w)

theorem shift_eq (x β : ℝ) (w : ℂ) : ((x : ℂ) + β) * w = ((x + β : ℝ) : ℂ) * w := by push_cast; ring

theorem shift_mem_cone (hw : w ∈ cone) {x β : ℝ} (h : 0 ≤ x + β) : ((x : ℂ) + β) * w ∈ cone := by
  rw [shift_eq]; exact ofReal_mul_mem_cone h hw

theorem shift_re_pos (hw : w ∈ cone) (hw0 : w ≠ 0) {x β : ℝ} (h : 0 < x + β) :
    0 < (((x : ℂ) + β) * w).re := by
  rw [shift_eq, re_ofReal_mul]; exact mul_pos h (cone_re_pos hw hw0)

theorem norm_shift (x β : ℝ) (h : 0 ≤ x + β) (w : ℂ) : ‖((x : ℂ) + β) * w‖ = (x + β) * ‖w‖ := by
  rw [shift_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

theorem hasDerivAt_shift (hw : w ∈ cone) (hw0 : w ≠ 0) (k : ℕ) {x β : ℝ} (h : 0 < x + β) :
    HasDerivAt (fun x : ℝ => w ^ k * deriv^[k] lf (((x : ℂ) + β) * w))
      (w ^ (k + 1) * deriv^[k + 1] lf (((x : ℂ) + β) * w)) x := by
  have hre := shift_re_pos hw hw0 h
  have hd : HasDerivAt (deriv^[k] lf) (deriv^[k + 1] lf (((x : ℂ) + β) * w)) (((x : ℂ) + β) * w) := by
    rw [iter_deriv_succ_apply]
    exact (iter_deriv_lf_analyticAt k hre).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun y : ℂ => (y + β) * w) w (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).add_const (β : ℂ)).mul_const w
  have := ((hd.comp (x : ℂ) hlin).const_mul (w ^ k)).comp_ofReal
  exact this.congr_deriv (by rw [pow_succ]; ring)

/-- Decay of the shifted derivatives: `‖w^k lf^{(k)}((x+β)w)‖ ≤ B ‖w‖^k e^{−(x+β)‖w‖/2}` once `(x+β)‖w‖ ≥ 1`. -/
theorem exists_norm_shift_le (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ cone, ∀ x β : ℝ, 0 ≤ x + β →
    1 ≤ (x + β) * ‖w‖ →
      ‖w ^ k * deriv^[k] lf (((x : ℂ) + β) * w)‖ ≤ B * ‖w‖ ^ k * Real.exp (-((x + β) * ‖w‖ / 2)) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iter_deriv_lf_le k one_pos
  refine ⟨B, hB0, fun w hw x β h0 h1 => ?_⟩
  have hn := norm_shift x β h0 w
  have h := hB _ (shift_mem_cone hw h0) (by rw [hn]; exact h1)
  rw [hn] at h
  rw [norm_mul, norm_pow]
  have hpow : 1 ≤ ((x + β) * ‖w‖) ^ k := one_le_pow₀ h1
  have hexp := Real.exp_pos (-((x + β) * ‖w‖ / 2))
  calc ‖w‖ ^ k * ‖deriv^[k] lf (((x : ℂ) + β) * w)‖
      ≤ ‖w‖ ^ k * (B * Real.exp (-((x + β) * ‖w‖ / 2)) / ((x + β) * ‖w‖) ^ k) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ‖w‖ ^ k * (B * Real.exp (-((x + β) * ‖w‖ / 2))) := by
        refine mul_le_mul_of_nonneg_left (div_le_self (by positivity) hpow) (by positivity)
    _ = _ := by ring

theorem continuousOn_shift (hw : w ∈ cone) (hw0 : w ≠ 0) (k : ℕ) {β : ℝ} :
    ContinuousOn (fun x : ℝ => w ^ k * deriv^[k] lf (((x : ℂ) + β) * w)) {x | 0 < x + β} :=
  fun _ hx => (hasDerivAt_shift hw hw0 k hx).continuousAt.continuousWithinAt

/-- Integrability of the shifted derivatives on `(a, ∞)`, `a ≥ 0`, `a + β > 0`. -/
theorem integrableOn_shift (hw : w ∈ cone) (hw0 : w ≠ 0) (k : ℕ) {a β : ℝ} (_ha : 0 ≤ a) (hβ : 0 ≤ β)
    (haβ : 0 < a + β) :
    IntegrableOn (fun x : ℝ => w ^ k * deriv^[k] lf (((x : ℂ) + β) * w)) (Ioi a) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_shift_le k
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set X : ℝ := max a (1 / ‖w‖) with hX
  have hcont := continuousOn_shift hw hw0 k (β := β)
  have hsub : ∀ x, a ≤ x → x ∈ {x : ℝ | 0 < x + β} := fun x hx => by
    show 0 < x + β; linarith
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a (1 / ‖w‖)), integrableOn_union]
  constructor
  · refine ((hcont.mono fun x hx => hsub x hx.1).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · have hint : IntegrableOn (fun x : ℝ => B * ‖w‖ ^ k * Real.exp (-(β * ‖w‖ / 2)) *
        Real.exp (-(‖w‖ / 2) * x)) (Ioi X) :=
      (exp_neg_integrableOn_Ioi X (by positivity)).const_mul _
    refine hint.mono' ((hcont.mono fun x hx => hsub x ((le_max_left _ _).trans (le_of_lt hx))
      ).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hxX : X < x := hx
    have hxa : a ≤ x := (le_max_left _ _).trans hxX.le
    have h1 : 1 ≤ (x + β) * ‖w‖ := by
      have : 1 / ‖w‖ ≤ x := (le_max_right _ _).trans hxX.le
      rw [div_le_iff₀ hw'] at this; nlinarith
    refine (hB w hw x β (by linarith) h1).trans (le_of_eq ?_)
    rw [mul_assoc (B * ‖w‖ ^ k), ← Real.exp_add]; ring_nf

theorem tendsto_shift (hw : w ∈ cone) (hw0 : w ≠ 0) (k : ℕ) {β : ℝ} :
    Tendsto (fun x : ℝ => w ^ k * deriv^[k] lf (((x : ℂ) + β) * w)) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_shift_le k
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hlim : Tendsto (fun x : ℝ => B * ‖w‖ ^ k * Real.exp (-((x + β) * ‖w‖ / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (x + β) * ‖w‖ / 2) atTop atTop := by
      have := (tendsto_atTop_add_const_right atTop β tendsto_id).atTop_mul_const (half_pos hw')
      refine this.congr fun x => ?_; simp; ring
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul (B * ‖w‖ ^ k)
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (max (-β) (1 / ‖w‖ - β))] with x hx
  have hx1 : -β ≤ x := (le_max_left _ _).trans hx
  have hx2 : 1 / ‖w‖ - β ≤ x := (le_max_right _ _).trans hx
  refine hB w hw x β (by linarith) ?_
  have : 1 / ‖w‖ ≤ x + β := by linarith
  rw [div_le_iff₀ hw'] at this; linarith

theorem summable_shift (hw : w ∈ cone) (hw0 : w ≠ 0) {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ => lf (((n : ℂ) + α) * w) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_shift_le 0
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hg : Summable fun n : ℕ => B * Real.exp (-(α * ‖w‖ / 2)) * Real.exp (-(‖w‖ / 2)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  obtain ⟨n0, hn0⟩ := exists_nat_ge (1 / ‖w‖)
  filter_upwards [eventually_ge_atTop n0] with n hn
  have h1 : 1 ≤ ((n : ℝ) + α) * ‖w‖ := by
    have : 1 / ‖w‖ ≤ (n : ℝ) := hn0.trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hw'] at this; nlinarith
  have := hB w hw n α (by positivity) h1
  simp only [pow_zero, one_mul, mul_one, Function.iterate_zero, id_eq] at this
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- **Euler–Maclaurin for `∑_n lf((n+α)w)`**, any order `N ≥ 1`, any `w` in the punctured cone. -/
theorem hasSum_lf_EM (hw : w ∈ cone) (hw0 : w ≠ 0) {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : N ≠ 0) :
    HasSum (fun n : ℕ => lf (((n : ℂ) + α) * w))
      ((∫ t in Ioi (0 : ℝ), Fk α w 0 t) + Fk α w 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • Fk α w k 0 +
        ((-1 : ℝ) ^ (N + 1) / (N ! : ℝ)) • ∫ t in Ioi (0 : ℝ),
          periodizedBernoulli N t • Fk α w N t) := by
  have h := EMPort.hasSum_of_summable (E := ℂ) hN (F := Fk α w)
    (fun k _ x hx => (hasDerivAt_shift hw hw0 k (by have : (0 : ℝ) ≤ x := hx; linarith)).hasDerivWithinAt)
    (fun k _ => tendsto_shift hw hw0 k)
    (integrableOn_shift hw hw0 0 le_rfl hα.le (by linarith))
    (integrableOn_shift hw hw0 N le_rfl hα.le (by linarith))
    (by simpa [Fk] using summable_shift hw hw0 hα)
  simpa [Fk] using h

end EM

/-! ### The remainder: uniform in the cone (the kill point of R7-3) -/

section Remainder

variable {α : ℝ}

theorem inv_pow_le (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 2 ≤ m) :
    ((t + α) ^ m)⁻¹ ≤ (α ^ (m - 2))⁻¹ * ((t + α) ^ 2)⁻¹ := by
  have h0 : 0 < t + α := by linarith
  rw [← mul_inv, ← Nat.sub_add_cancel hm, pow_add, Nat.add_sub_cancel]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.le (by linarith) _) (by positivity)

theorem integrableOn_inv_sq (hα : 0 < α) : IntegrableOn (fun t : ℝ => ((t + α) ^ 2)⁻¹) (Ioi 0) := by
  set c : ℝ := min 1 (α ^ 2)
  have hc : 0 < c := lt_min one_pos (by positivity)
  refine (integrable_inv_one_add_sq.const_mul c⁻¹).integrableOn.mono'
    (by fun_prop : Measurable fun t : ℝ => ((t + α) ^ 2)⁻¹).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_inv]
  apply inv_anti₀ (by positivity)
  have h1 : c ≤ 1 := min_le_left _ _
  have h2 : c ≤ α ^ 2 := min_le_right _ _
  nlinarith

theorem integrableOn_inv_pow (hα : 0 < α) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun t : ℝ => ((t + α) ^ m)⁻¹) (Ioi 0) := by
  refine ((integrableOn_inv_sq hα).const_mul (α ^ (m - 2))⁻¹).mono'
    (by fun_prop : Measurable fun t : ℝ => ((t + α) ^ m)⁻¹).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_pow_le hα ht0.le hm

theorem Fk_eq_gk (hα : 0 < α) (w : ℂ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Fk α w m t = gk m (((t : ℂ) + α) * w) * ((((t + α) ^ m)⁻¹ : ℝ) : ℂ) := by
  have h0 : ((t : ℂ) + α) ≠ 0 := by
    rw [show ((t : ℂ) + α) = ((t + α : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (show (0 : ℝ) < t + α by linarith).ne'
  rw [Fk, gk]; push_cast; rw [mul_pow]; field_simp

/-- **The remainder of Euler–Maclaurin is "polynomial + `O(‖w‖^J)`" uniformly on the cone**, for `N ≥ J + 2`. -/
theorem coneExp_remainder (hα : 0 < α) {N J : ℕ} (hJ : 1 ≤ J) (hJN : J + 2 ≤ N) :
    ConeExp J (fun w => ∫ t in Ioi (0 : ℝ), periodizedBernoulli N t • Fk α w N t) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, C, hc⟩ := coneExp_gk m hJ
  obtain ⟨CB, hCB0, hCB⟩ := EMPort.exists_norm_integral_Ioi_periodizedBernoulli_smul_le (E := ℂ) (m + 1)
  set ph : ℕ → ℝ → ℝ := fun j t => ((t + α) ^ (m + 1 - j))⁻¹ with hph
  have hphint : ∀ j ∈ Finset.range J, IntegrableOn (ph j) (Ioi 0) := fun j hj =>
    integrableOn_inv_pow hα (by have := Finset.mem_range.1 hj; omega)
  set K : ℕ → ℂ := fun j => ∫ t in Ioi (0 : ℝ), periodizedBernoulli (m + 1) t • ((ph j t : ℝ) : ℂ) with hK
  set I : ℝ := ∫ t in Ioi (0 : ℝ), ((t + α) ^ 2)⁻¹
  set D : ℝ := CB * (C * (α ^ (m + 1 - J - 2))⁻¹ * I)
  refine ⟨fun j => c j * K j, D, fun w hw hw0 => ?_⟩
  -- split `Fk = Q + Err`
  set Q : ℝ → ℂ := fun t => ∑ j ∈ Finset.range J, c j * w ^ j * ((ph j t : ℝ) : ℂ) with hQ
  set Err : ℝ → ℂ := fun t => Fk α w (m + 1) t - Q t with hErr
  have hFint : IntegrableOn (Fk α w (m + 1)) (Ioi 0) :=
    integrableOn_shift hw hw0 (m + 1) le_rfl hα.le (by linarith)
  have hQint : IntegrableOn Q (Ioi 0) := by
    refine integrable_finsetSum _ fun j hj => ?_
    have hi : IntegrableOn (fun t : ℝ => ((ph j t : ℝ) : ℂ)) (Ioi 0) := (hphint j hj).ofReal
    exact hi.const_mul _
  have hErrint : IntegrableOn Err (Ioi 0) := hFint.sub hQint
  have hsplit : (∫ t in Ioi (0 : ℝ), periodizedBernoulli (m + 1) t • Fk α w (m + 1) t) =
      (∫ t in Ioi (0 : ℝ), periodizedBernoulli (m + 1) t • Q t) +
        ∫ t in Ioi (0 : ℝ), periodizedBernoulli (m + 1) t • Err t := by
    rw [← integral_add (EMPort.IntegrableOn.periodizedBernoulli_smul_Ioi hQint)
      (EMPort.IntegrableOn.periodizedBernoulli_smul_Ioi hErrint)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hErr, smul_sub]; ring
  have hQval : (∫ t in Ioi (0 : ℝ), periodizedBernoulli (m + 1) t • Q t) =
      ∑ j ∈ Finset.range J, c j * K j * w ^ j := by
    have hpt : ∀ t : ℝ, periodizedBernoulli (m + 1) t • Q t = ∑ j ∈ Finset.range J,
        (c j * w ^ j) * (periodizedBernoulli (m + 1) t • ((ph j t : ℝ) : ℂ)) := by
      intro t
      simp only [hQ, Finset.smul_sum, Complex.real_smul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    have hint : ∀ j ∈ Finset.range J, IntegrableOn (fun t : ℝ => (c j * w ^ j) *
        (periodizedBernoulli (m + 1) t • ((ph j t : ℝ) : ℂ))) (Ioi 0) := by
      intro j hj
      have hi : IntegrableOn (fun t : ℝ => periodizedBernoulli (m + 1) t • ((ph j t : ℝ) : ℂ)) (Ioi 0) :=
        EMPort.IntegrableOn.periodizedBernoulli_smul_Ioi (hphint j hj).ofReal
      exact hi.const_mul _
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; ring
  -- the error term
  have hErrle : ∀ t ∈ Ioi (0 : ℝ), ‖Err t‖ ≤ C * (α ^ (m + 1 - J - 2))⁻¹ * ‖w‖ ^ J * ((t + α) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have hta : 0 < t + α := by linarith
    have hz := hc (((t : ℂ) + α) * w) (shift_mem_cone hw (x := t) (β := α) (by linarith)) (by
      rw [shift_eq]; exact mul_ne_zero (by exact_mod_cast hta.ne') hw0)
    rw [norm_shift t α hta.le] at hz
    have hE : Err t = (gk (m + 1) (((t : ℂ) + α) * w) -
        ∑ j ∈ Finset.range J, c j * (((t : ℂ) + α) * w) ^ j) * ((((t + α) ^ (m + 1))⁻¹ : ℝ) : ℂ) := by
      simp only [hErr]
      rw [Fk_eq_gk hα w (m + 1) ht0, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j ≤ m + 1 := by have := Finset.mem_range.1 hj; omega
      simp only [hph]
      push_cast
      have hne : ((t : ℂ) + α) ≠ 0 := by
        rw [show ((t : ℂ) + α) = ((t + α : ℝ) : ℂ) by push_cast; ring]
        exact_mod_cast hta.ne'
      obtain ⟨r, hr⟩ : ∃ r, m + 1 = r + j := ⟨m + 1 - j, by omega⟩
      rw [hr, Nat.add_sub_cancel, mul_pow, pow_add]
      field_simp
    rw [hE, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hJm : J ≤ m + 1 := by omega
    have hpow : ((t + α) * ‖w‖) ^ J * ((t + α) ^ (m + 1))⁻¹ = ‖w‖ ^ J * ((t + α) ^ (m + 1 - J))⁻¹ := by
      obtain ⟨r, hr⟩ : ∃ r, m + 1 = r + J := ⟨m + 1 - J, by omega⟩
      rw [hr, Nat.add_sub_cancel, mul_pow, pow_add]
      field_simp
    have hinv := inv_pow_le hα ht0 (m := m + 1 - J) (by omega)
    have hCnn : 0 ≤ C * ((t + α) * ‖w‖) ^ J := (norm_nonneg _).trans hz
    have hC0 : 0 ≤ C := by
      rcases eq_or_lt_of_le (show 0 ≤ ((t + α) * ‖w‖) ^ J by positivity) with h | h
      · have : ((t + α) * ‖w‖) ^ J ≠ 0 := by
          have : 0 < (t + α) * ‖w‖ := mul_pos hta (norm_pos_iff.2 hw0)
          positivity
        exact absurd h.symm this
      · exact nonneg_of_mul_nonneg_left hCnn h
    calc ‖gk (m + 1) (((t : ℂ) + α) * w) - ∑ j ∈ Finset.range J, c j * (((t : ℂ) + α) * w) ^ j‖ *
          ((t + α) ^ (m + 1))⁻¹
        ≤ C * ((t + α) * ‖w‖) ^ J * ((t + α) ^ (m + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hz (by positivity)
      _ = C * ‖w‖ ^ J * ((t + α) ^ (m + 1 - J))⁻¹ := by rw [mul_assoc, hpow]; ring
      _ ≤ C * ‖w‖ ^ J * ((α ^ (m + 1 - J - 2))⁻¹ * ((t + α) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hIntErr : ∫ t in Ioi (0 : ℝ), ‖Err t‖ ≤ C * (α ^ (m + 1 - J - 2))⁻¹ * ‖w‖ ^ J * I := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hErrint.norm ((integrableOn_inv_sq hα).const_mul _) measurableSet_Ioi hErrle
  have hfin := (hCB Err hErrint).trans (mul_le_mul_of_nonneg_left hIntErr hCB0)
  beta_reduce
  rw [hsplit, hQval, add_sub_cancel_left]
  refine hfin.trans (le_of_eq ?_)
  ring

end Remainder

/-! ### The integral term: `∫_0^∞ lf((x+α)w) dx = π²/(6w) + α log w + const − (polynomial + O(‖w‖^J))` -/

section MainIntegral

variable {w : ℂ}

theorem lf_eq_tsum {z : ℂ} (hz : 0 < z.re) :
    lf z = ∑' n : ℕ, Complex.exp (-z) ^ n / n := by
  have h : ‖Complex.exp (-z)‖ < 1 := by rw [Complex.norm_exp]; simpa using hz
  exact ((hasSum_taylorSeries_neg_log h).tsum_eq).symm

/-- `∫_0^∞ lf(s w) ds = ζ(2)/w = π²/(6w)` for `Re w > 0`: termwise, no contour rotation. -/
theorem integral_lf_Ioi_zero (hw : 0 < w.re) :
    ∫ s in Ioi (0 : ℝ), lf ((s : ℂ) * w) = (Real.pi : ℂ) ^ 2 / 6 / w := by
  set F : ℕ → ℝ → ℂ := fun n s => Complex.exp (-((s : ℂ) * w)) ^ n / n with hF
  have hexp : ∀ (n : ℕ) (s : ℝ), Complex.exp (-((s : ℂ) * w)) ^ n = Complex.exp ((-(n : ℂ) * w) * s) := by
    intro n s; rw [← Complex.exp_nat_mul]; ring_nf
  have hre : ∀ n : ℕ, 0 < n → (-(n : ℂ) * w).re < 0 := by
    intro n hn
    have : (-(n : ℂ) * w).re = -((n : ℝ) * w.re) := by simp
    rw [this]; have : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  have hint : ∀ n, IntegrableOn (F n) (Ioi 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    · simp only [hF, hexp]
      exact (integrableOn_exp_mul_complex_Ioi (hre n hn) 0).div_const _
  have hval : ∀ n : ℕ, ∫ s in Ioi (0 : ℝ), F n s = 1 / ((n : ℂ) ^ 2 * w) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    · simp only [hF, hexp]
      rw [integral_div, integral_exp_mul_complex_Ioi (hre n hn) 0]
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw
      field_simp; simp
  have hnorm : ∀ n : ℕ, ∫ s in Ioi (0 : ℝ), ‖F n s‖ = 1 / ((n : ℝ) ^ 2 * w.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    · have hpt : ∀ s : ℝ, ‖F n s‖ = Real.exp ((-(n : ℝ) * w.re) * s) / n := by
        intro s
        simp only [hF, hexp, norm_div, Complex.norm_exp, Complex.norm_natCast]
        congr 2; simp
      simp_rw [hpt]
      have hneg : -(n : ℝ) * w.re < 0 := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith
      rw [integral_div, integral_exp_mul_Ioi hneg 0]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp; simp
  have hsum : Summable fun n => ∫ s in Ioi (0 : ℝ), ‖F n s‖ := by
    simp_rw [hnorm]
    have := (Real.summable_one_div_nat_pow (p := 2)).2 one_lt_two
    refine (this.div_const w.re).congr fun n => ?_
    rw [div_div]
  have htsum := integral_tsum_of_summable_integral_norm hint hsum
  have hcongr : ∫ s in Ioi (0 : ℝ), lf ((s : ℂ) * w) = ∫ s in Ioi (0 : ℝ), ∑' n, F n s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    have : 0 < ((s : ℂ) * w).re := by rw [re_ofReal_mul]; exact mul_pos hs0 hw
    simp only [hF]; exact lf_eq_tsum this
  rw [hcongr, ← htsum]
  simp_rw [hval]
  have hz := (Complex.hasSum_ofReal.2 hasSum_zeta_two).div_const w
  rw [show (fun n : ℕ => 1 / ((n : ℂ) ^ 2 * w)) = fun n : ℕ => ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ) / w by
    funext n; push_cast; rw [div_div]]
  rw [hz.tsum_eq]; push_cast; ring

/-- Shift: `∫_0^∞ g(x+α) dx = ∫_α^∞ g`. -/
theorem integral_Ioi_comp_add {g : ℝ → ℂ} {α : ℝ} (h0 : IntegrableOn (fun x => g (x + α)) (Ioi 0))
    (hα : IntegrableOn g (Ioi α)) : ∫ x in Ioi (0 : ℝ), g (x + α) = ∫ x in Ioi α, g x := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 h0 tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi α hα (tendsto_atTop_add_const_right atTop α tendsto_id)
  refine tendsto_nhds_unique h1 (h2.congr fun M => ?_)
  simp only [id_eq]
  rw [intervalIntegral.integral_comp_add_right, zero_add]

theorem u0_continuousAt {z : ℂ} (hz : 0 < z.re) : ContinuousAt u0 z :=
  (lf_analyticAt hz).continuousAt.add (continuousAt_clog (Or.inl hz))

/-- `U α w = ∫_0^α u0(s w) ds` is "polynomial + `O(‖w‖^J)`" on the cone, and `u0(s w)` is integrable there. -/
theorem integrableOn_u0_Ioc (hw : w ∈ cone) (hw0 : w ≠ 0) {α : ℝ} (_hα : 0 < α) {J : ℕ} (hJ : 1 ≤ J) :
    IntegrableOn (fun s : ℝ => u0 ((s : ℂ) * w)) (Ioc 0 α) := by
  obtain ⟨c, C, hc⟩ := coneExp_u0 hJ
  have hcont : ContinuousOn (fun s : ℝ => u0 ((s : ℂ) * w)) (Ioc 0 α) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs.1
    have : 0 < ((s : ℂ) * w).re := by rw [re_ofReal_mul]; exact mul_pos hs0 (cone_re_pos hw hw0)
    exact (ContinuousAt.comp (g := u0) (f := fun s : ℝ => (s : ℂ) * w) (u0_continuousAt this)
      (by fun_prop)).continuousWithinAt
  have hpoly : ContinuousOn (fun s : ℝ => ∑ j ∈ Finset.range J, c j * ((s : ℂ) * w) ^ j) (Icc 0 α) := by
    fun_prop
  have hP : IntegrableOn (fun s : ℝ => ∑ j ∈ Finset.range J, c j * ((s : ℂ) * w) ^ j) (Ioc 0 α) :=
    (hpoly.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hE : IntegrableOn (fun s : ℝ => u0 ((s : ℂ) * w) - ∑ j ∈ Finset.range J, c j * ((s : ℂ) * w) ^ j)
      (Ioc 0 α) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hcont.sub (hpoly.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
      (|C| * (α * ‖w‖) ^ J) ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_))
    have hs0 : (0 : ℝ) < s := hs.1
    have hmem := ofReal_mul_mem_cone hs0.le hw
    have h := hc _ hmem (mul_ne_zero (by exact_mod_cast hs0.ne') hw0)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h
    refine h.trans ?_
    have h1 : (s * ‖w‖) ^ J ≤ (α * ‖w‖) ^ J :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)) _
    calc C * (s * ‖w‖) ^ J ≤ |C| * (s * ‖w‖) ^ J := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (α * ‖w‖) ^ J := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  exact (hE.add hP).congr_fun (fun s _ => by simp) measurableSet_Ioc

theorem coneExp_U {α : ℝ} (hα : 0 < α) {J : ℕ} (hJ : 1 ≤ J) :
    ConeExp J (fun w => ∫ s in Ioc (0 : ℝ) α, u0 ((s : ℂ) * w)) := by
  obtain ⟨c, C, hc⟩ := coneExp_u0 hJ
  set d : ℕ → ℂ := fun j => c j * ∫ s in Ioc (0 : ℝ) α, ((s : ℂ) ^ j) with hd
  refine ⟨d, |C| * α ^ J * α, fun w hw hw0 => ?_⟩
  have hpoly : ∀ j, IntegrableOn (fun s : ℝ => (s : ℂ) ^ j) (Ioc 0 α) := fun j =>
    ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ j).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hint := integrableOn_u0_Ioc hw hw0 hα hJ
  have hsplit : (∫ s in Ioc (0 : ℝ) α, u0 ((s : ℂ) * w)) - ∑ j ∈ Finset.range J, d j * w ^ j =
      ∫ s in Ioc (0 : ℝ) α, (u0 ((s : ℂ) * w) - ∑ j ∈ Finset.range J, c j * ((s : ℂ) * w) ^ j) := by
    rw [integral_sub hint (integrable_finsetSum _ fun j _ => (hpoly j).const_mul (c j * w ^ j) |>.congr
      (Eventually.of_forall fun s => by simp only; ring) |> fun h => h), integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hd, mul_pow]
      rw [← integral_const_mul, ← integral_mul_const]
      congr 1; funext s; ring
    · exact fun j _ => ((hpoly j).const_mul (c j * w ^ j)).congr
        (Eventually.of_forall fun s => by simp only; ring)
  rw [hsplit]
  have hb : ∀ s ∈ Ioc (0 : ℝ) α, ‖u0 ((s : ℂ) * w) - ∑ j ∈ Finset.range J, c j * ((s : ℂ) * w) ^ j‖ ≤
      |C| * α ^ J * ‖w‖ ^ J := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs.1
    have h := hc _ (ofReal_mul_mem_cone hs0.le hw) (mul_ne_zero (by exact_mod_cast hs0.ne') hw0)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, mul_pow] at h
    refine h.trans ?_
    have h1 : s ^ J ≤ α ^ J := pow_le_pow_left₀ hs0.le hs.2 _
    rw [mul_assoc]
    calc C * (s ^ J * ‖w‖ ^ J) ≤ |C| * (s ^ J * ‖w‖ ^ J) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (α ^ J * ‖w‖ ^ J) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (abs_nonneg _)
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hb).trans (le_of_eq ?_)
  rw [Real.volume_real_Ioc_of_le hα.le, sub_zero]; ring

end MainIntegral

/-! ### Assembly -/

section Assembly

variable {w : ℂ} {α : ℝ}

/-- `Λ α = ∫_0^α log s ds` (a constant; its value is not needed). -/
noncomputable def Λ (α : ℝ) : ℂ := ∫ s in Ioc (0 : ℝ) α, ((Real.log s : ℝ) : ℂ)

theorem integral_Fk0 (hw : w ∈ cone) (hw0 : w ≠ 0) (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), Fk α w 0 t = (Real.pi : ℂ) ^ 2 / 6 / w + α * Complex.log w + Λ α -
      ∫ s in Ioc (0 : ℝ) α, u0 ((s : ℂ) * w) := by
  have hre := cone_re_pos hw hw0
  -- integrability of `lf(s w)` on `(α, ∞)` and of `Fk 0` on `(0, ∞)`
  have hIoi : IntegrableOn (fun s : ℝ => lf ((s : ℂ) * w)) (Ioi α) := by
    have := integrableOn_shift hw hw0 0 hα.le le_rfl (a := α) (β := 0) (by linarith)
    simpa using this
  have hF0 : IntegrableOn (fun x : ℝ => lf (((x + α : ℝ) : ℂ) * w)) (Ioi 0) := by
    have := integrableOn_shift hw hw0 0 le_rfl hα.le (a := 0) (β := α) (by linarith)
    simpa using this
  have e1 : ∫ t in Ioi (0 : ℝ), Fk α w 0 t = ∫ s in Ioi α, lf ((s : ℂ) * w) := by
    rw [← integral_Ioi_comp_add (g := fun s : ℝ => lf ((s : ℂ) * w)) hF0 hIoi]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [Fk]
  -- on `(0, α]`: `lf(s w) = u0(s w) − log s − log w`
  have hpt : ∀ s ∈ Ioc (0 : ℝ) α, lf ((s : ℂ) * w) =
      u0 ((s : ℂ) * w) - ((Real.log s : ℝ) : ℂ) - Complex.log w := by
    intro s hs
    rw [u0, Complex.log_ofReal_mul hs.1 hw0]; ring
  have hlogint : IntegrableOn (fun s : ℝ => ((Real.log s : ℝ) : ℂ)) (Ioc 0 α) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le).1 intervalIntegral.intervalIntegrable_log').ofReal
  have hu := integrableOn_u0_Ioc hw hw0 hα (le_refl 1)
  have hconst : IntegrableOn (fun _ : ℝ => Complex.log w) (Ioc 0 α) := integrableOn_const measure_Ioc_lt_top.ne
  have hIoc : IntegrableOn (fun s : ℝ => lf ((s : ℂ) * w)) (Ioc 0 α) :=
    ((hu.sub hlogint).sub hconst).congr_fun (fun s hs => (hpt s hs).symm) measurableSet_Ioc
  have e2 : ∫ s in Ioc (0 : ℝ) α, lf ((s : ℂ) * w) =
      (∫ s in Ioc (0 : ℝ) α, u0 ((s : ℂ) * w)) - Λ α - α * Complex.log w := by
    have h1 : IntegrableOn (fun s : ℝ => u0 ((s : ℂ) * w) - ((Real.log s : ℝ) : ℂ)) (Ioc 0 α) :=
      hu.sub hlogint
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_sub h1 hconst,
      integral_sub hu hlogint, setIntegral_const, Real.volume_real_Ioc_of_le hα.le, sub_zero,
      Complex.real_smul, Λ]
  have e3 := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := α)) measurableSet_Ioi hIoc hIoi
  rw [Ioc_union_Ioi_eq_Ioi hα.le, integral_lf_Ioi_zero hre, e2] at e3
  rw [e1]
  linear_combination -e3

/-- The Euler–Maclaurin decomposition and every piece's expansion. -/
noncomputable def Lsum (α : ℝ) (w : ℂ) : ℂ := ∑' n : ℕ, lf (((n : ℂ) + α) * w)

/-- `bc k = B'_{k+1}/(k+1)!`. -/
noncomputable def bc (k : ℕ) : ℝ := (bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)

theorem Fk_succ_zero (hα : 0 < α) (w : ℂ) (k : ℕ) :
    Fk α w (k + 1) 0 = ((α ^ (k + 1))⁻¹ : ℝ) * gk (k + 1) ((α : ℂ) * w) := by
  have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  rw [Fk, gk]; push_cast; rw [mul_pow, zero_add]; field_simp

theorem Fk_zero_zero (w : ℂ) : Fk α w 0 0 = lf ((α : ℂ) * w) := by simp [Fk]

/-- **The cone expansion in the variable `w`**: for `α > 0` and `J ≥ 1`,
`∑_n lf((n+α)w) − π²/(6w) − (α − 1/2) log w` is "polynomial of degree `< J` + `O(‖w‖^J)`" uniformly on the
punctured cone. -/
theorem coneExp_Lsum (hα : 0 < α) {J : ℕ} (hJ : 1 ≤ J) :
    ConeExp J (fun w => Lsum α w - (Real.pi : ℂ) ^ 2 / 6 / w - ((α : ℂ) - 1 / 2) * Complex.log w) := by
  set N := J + 2 with hN
  -- the four pieces
  have P1 : ConeExp J (fun w => Λ α - ∫ s in Ioc (0 : ℝ) α, u0 ((s : ℂ) * w)) :=
    (ConeExp.const hJ _).sub (coneExp_U hα hJ)
  have P2 : ConeExp J (fun w => (1 / 2 : ℂ) * (u0 ((α : ℂ) * w) - ((Real.log α : ℝ) : ℂ))) :=
    (((coneExp_u0 hJ).comp_mul hα).sub (ConeExp.const hJ _)).const_mul _
  have P3 : ConeExp J (fun w => ∑ k ∈ Finset.range (N - 1),
      (bc (k + 1) : ℂ) * ((((α ^ (k + 1))⁻¹ : ℝ) : ℂ) * gk (k + 1) ((α : ℂ) * w))) :=
    ConeExp.sum _ fun k _ => (((coneExp_gk k hJ).comp_mul hα).const_mul _).const_mul _
  have P4 : ConeExp J (fun w => ((((-1 : ℝ) ^ (N + 1) / (N ! : ℝ)) : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), periodizedBernoulli N t • Fk α w N t) :=
    (coneExp_remainder hα hJ (by omega)).const_mul _
  refine (((P1.add P2).sub P3).add P4).congr fun w hw hw0 => ?_
  have hEM := (hasSum_lf_EM hw hw0 hα (N := N) (by omega)).tsum_eq
  rw [Lsum, hEM, integral_Fk0 hw hw0 hα, Fk_zero_zero]
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [hn, Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Fk_succ_zero hα, Complex.real_smul, Fk_zero_zero]
  have hb0 : ((bernoulli' (0 + 1) : ℝ) / ((0 + 1)! : ℝ)) = 1 / 2 := by
    simp [bernoulli'_one]
  rw [hb0]
  have hlog : lf ((α : ℂ) * w) = u0 ((α : ℂ) * w) - ((Real.log α : ℝ) : ℂ) - Complex.log w := by
    rw [u0, Complex.log_ofReal_mul hα hw0]; ring
  rw [hlog]
  simp only [bc]
  push_cast
  ring

end Assembly

/-! ### In the variable `τ`, and the generating function -/

section Tau

/-- **R7-3: the cone expansion of `log F_{a,p}(e^{−τ})` to every order.** For `p, a ≥ 1` and every `J ≥ 1` there are
`c_0, …, c_{J−1}` and ONE constant `C` such that for every `τ ≠ 0` with `|Im τ| ≤ Re τ`,
`‖∑_k lf((pk+a)τ) − π²/(6pτ) − (a/p − 1/2) log τ − ∑_{j<J} c_j τ^j‖ ≤ C ‖τ‖^J`
(`lf z = −log(1 − e^{−z})`; `exp ∑_k lf((pk+a)τ) = ∏_k (1 − e^{−(pk+a)τ})⁻¹`, see `hasSum_partsMod`). -/
theorem cone_expansion {p a : ℕ} (hp : 0 < p) (ha : 0 < a) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ c : ℕ → ℂ, ∃ C : ℝ, ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 →
      ‖(∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ)) - (Real.pi : ℂ) ^ 2 / (6 * p * τ) -
        ((a : ℂ) / p - 1 / 2) * Complex.log τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤ C * ‖τ‖ ^ J := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hα : (0 : ℝ) < (a : ℝ) / p := div_pos (by exact_mod_cast ha) hp'
  have h := ((coneExp_Lsum hα hJ).comp_mul hp').add
    (ConeExp.const hJ ((((a : ℝ) / p : ℝ) - 1 / 2 : ℂ) * ((Real.log p : ℝ) : ℂ)))
  obtain ⟨c, C, hc⟩ := h.congr (H := fun τ => (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ)) -
      (Real.pi : ℂ) ^ 2 / (6 * p * τ) - ((a : ℂ) / p - 1 / 2) * Complex.log τ) (fun τ hτ hτ0 => by
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hsum : Lsum ((a : ℝ) / p) ((p : ℝ) * τ) = ∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ) := by
      rw [Lsum]
      refine tsum_congr fun k => ?_
      congr 1; push_cast; field_simp
    rw [hsum, Complex.log_ofReal_mul hp' hτ0]
    push_cast
    field_simp
    ring)
  exact ⟨c, C, fun τ h1 h0 => hc τ h1 h0⟩

theorem summable_lf_arith {p a : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.re) :
    Summable fun k : ℕ => lf (((p * k + a : ℕ) : ℂ) * τ) := by
  have hg : Summable fun k : ℕ => 3 / 2 * Real.exp (-τ.re) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  obtain ⟨k0, hk0⟩ := exists_nat_ge (Real.log 2 / τ.re)
  filter_upwards [eventually_ge_atTop k0] with k hk
  have hk1 : (k : ℝ) ≤ ((p * k + a : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left k hp).trans (Nat.le_add_right _ _)
  have hre : (((p * k + a : ℕ) : ℂ) * τ).re = ((p * k + a : ℕ) : ℝ) * τ.re := by
    rw [show (((p * k + a : ℕ) : ℂ)) = (((p * k + a : ℕ) : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
  have hkre : (k : ℝ) * τ.re ≤ ((p * k + a : ℕ) : ℝ) * τ.re := mul_le_mul_of_nonneg_right hk1 hτ.le
  have hlog : Real.log 2 ≤ (k : ℝ) * τ.re := by
    have : Real.log 2 / τ.re ≤ k := hk0.trans (by exact_mod_cast hk)
    rwa [div_le_iff₀ hτ] at this
  refine (norm_lf_le (by rw [hre]; linarith)).trans ?_
  rw [hre, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)

theorem exp_lf {z : ℂ} (hz : 0 < z.re) : Complex.exp (lf z) = (1 - Complex.exp (-z))⁻¹ := by
  rw [lf, Complex.exp_neg, Complex.exp_log (slitPlane_ne_zero (one_sub_exp_mem_slitPlane hz))]

open Finset in
/-- **The generating function.** For `0 < a < p` and `Re τ > 0`,
`∑_n #{partitions of n into parts ≡ a (mod p)} e^{−nτ} = exp ∑_k lf((pk+a)τ)`. -/
theorem hasSum_partsMod {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun n => (#(Nat.Partition.restricted n (fun i => i % p = a)) : ℂ) * Complex.exp (-τ) ^ n)
      (Complex.exp (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ))) := by
  set P : ℕ → Prop := fun i => i % p = a with hP
  set q := Complex.exp (-τ) with hq
  have hq1 : ‖q‖ < 1 := by rw [hq, Complex.norm_exp]; simpa using hτ
  set g : ℕ → ℂ := fun i => if P (i + 1) then lf (((i + 1 : ℕ) : ℂ) * τ) else 0 with hg
  have hfac : ∀ i, facVal P i q = Complex.exp (g i) := by
    intro i
    simp only [facVal, hg]
    split_ifs with h
    · have hre : 0 < (((i + 1 : ℕ) : ℂ) * τ).re := by
        rw [show (((i + 1 : ℕ) : ℂ)) = (((i + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
        exact mul_pos (by positivity) hτ
      rw [exp_lf hre, hq, ← Complex.exp_nat_mul]; push_cast; ring_nf
    · simp
  set e : ℕ → ℕ := fun k => p * k + a - 1 with he
  have hinj : Function.Injective e := by
    intro k l hkl
    simp only [he] at hkl
    have : p * k = p * l := by omega
    exact Nat.eq_of_mul_eq_mul_left hp this
  have hcomp : g ∘ e = fun k => lf (((p * k + a : ℕ) : ℂ) * τ) := by
    funext k
    have h1 : p * k + a - 1 + 1 = p * k + a := by omega
    have h2 : P (p * k + a) := by simp only [hP]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hap]
    simp only [Function.comp, hg, he, h1, h2, ↓reduceIte]
  have hoff : ∀ i, i ∉ Set.range e → g i = 0 := by
    intro i hi
    simp only [hg]
    split_ifs with h
    · exfalso; apply hi
      refine ⟨(i + 1) / p, ?_⟩
      have := Nat.div_add_mod (i + 1) p
      simp only [hP] at h
      simp only [he]; omega
    · rfl
  have hsum : HasSum g (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ)) := by
    rw [← hinj.hasSum_iff hoff, hcomp]
    exact (summable_lf_arith hp hτ).hasSum
  have hG : Tendsto (fun N => ∏ i ∈ range N, facVal P i q) atTop
      (𝓝 (Complex.exp (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ)))) := by
    simp_rw [hfac, ← Complex.exp_sum]
    exact (Complex.continuous_exp.tendsto _).comp hsum.tendsto_sum_nat
  exact (hasSum_card_restricted P hq1 hG).1

end Tau

end MetaMathlibExt.PartitionsModPrimeJensen.PartsModCone
