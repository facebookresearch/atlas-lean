/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GompertzSurfaceLoss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward trajectories and bounded controls for the surface-loss model

The surface-normalized field controls small positive volumes. An added linear loss changes
its upper-boundary sign. The early postoperative equation is a different field, whose cube-root
profile is meaningful as a volume only before extinction or after truncation at zero.
The final controlled phase is multiplicative; controls and their integrals are taken on `[0,T]`.

Source: Sumit Roy, *A Mathematical Model to Predict Growth and Treatment for UPS Cancer*,
<https://doi.org/10.1007/s11538-026-01694-4>, author's version
<https://arxiv.org/html/2512.21620v3>, Theorem 2.1, Proposition 2, Theorems 4.1 and 4.4.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

open Domains.Biology.CancerGenomics.GompertzSurfaceLoss

namespace Domains.Biology.CancerGenomics.GompertzSurfaceDynamics

/-- `x` is a forward volume for `f` from time `a` if, for every `t ≥ a`, `x(t) ≥ 0` and
`x′(t) = f(x(t))`, with derivative taken within `[a,∞)`. At `t = a` only the right derivative
is required. No condition is imposed before `a`, or on staying at zero after a hit. -/
def IsForwardVolume (f : ℝ → ℝ) (a : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici a, 0 ≤ x t ∧ HasDerivWithinAt x (f (x t)) (Ici a) t

/-- The growth rate per unit surface factor is `g(v) = r v^(1/3) log(K/v) − loss` for
`v > 0`. The same real expression has value `−loss` at `v = 0`. -/
noncomputable def surfaceRate (r K loss v : ℝ) : ℝ := r * v ^ (1 / 3 : ℝ) * Real.log (K / v) - loss

/-- For `v > 0`, the Gompertz field `f(v) = r v log(K/v) − loss v^(2/3)` factors as
`f(v) = v^(2/3) g(v)`, where the surface rate is `g(v) = r v^(1/3) log(K/v) − loss`. -/
theorem growth_eq_surface_mul {v : ℝ} (hv : 0 < v) (r K loss : ℝ) :
    growth r K loss v = v ^ (2 / 3 : ℝ) * surfaceRate r K loss v := by
  have h : v ^ (2 / 3 : ℝ) * v ^ (1 / 3 : ℝ) = v := by
    rw [← Real.rpow_add hv]; norm_num
  unfold growth surfaceRate
  calc
    _ = r * Real.log (K / v) * v - loss * v ^ (2 / 3 : ℝ) := by ring
    _ = _ := by
      conv_lhs => arg 1; rhs; rw [← h]
      ring

/-- As volume tends to zero from above, the surface rate tends to the negative loss coefficient. -/
theorem surfaceRate_tendsto_zero_right (r loss : ℝ) {K : ℝ} (hK : 0 < K) :
    Tendsto (surfaceRate r K loss) (𝓝[>] 0) (𝓝 (-loss)) := by
  have hc : Tendsto (fun v : ℝ ↦ v ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const (q := (1 / 3 : ℝ)) (by norm_num)).continuousAt
      (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using h
  have hl := tendsto_log_mul_rpow_nhdsGT_zero (r := (1 / 3 : ℝ)) (by norm_num)
  have h := (((hc.const_mul (Real.log K)).sub hl).const_mul r).sub_const loss
  apply (show Tendsto _ _ (𝓝 (-loss)) by simpa using h).congr'
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  rw [surfaceRate, Real.log_div hK.ne' hv.ne', one_div]
  ring

/-- If `K > 0` and `loss > 0`, then for any real rate `r` there is `d > 0` such that for
all `0 < v < d`, the surface rate satisfies `g(v) ≤ −loss/2` and the growth field satisfies
`f(v) ≤ −(loss/2) v^(2/3)`. Both bounds hold on the same interval. -/
theorem small_volume_drift (r : ℝ) {K loss : ℝ} (hK : 0 < K) (hloss : 0 < loss) :
    ∃ d > 0, ∀ v ∈ Ioo 0 d, surfaceRate r K loss v ≤ -loss / 2 ∧
      growth r K loss v ≤ -(loss / 2) * v ^ (2 / 3 : ℝ) := by
  have h := (surfaceRate_tendsto_zero_right r loss hK).eventually_lt_const
    (show -loss < -loss / 2 by linarith)
  obtain ⟨d, hd, hdv⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
  refine ⟨d, hd, fun v hv ↦ ⟨(hdv hv).le, ?_⟩⟩
  rw [growth_eq_surface_mul hv.1, mul_comm, ← neg_div]
  exact mul_le_mul_of_nonneg_right (hdv hv).le (Real.rpow_nonneg hv.1.le _)

/-- At a positive boundary `b`, the adjusted drift `f(b) − δ b` is nonpositive if and only if
`r log(K/b) − loss b^(−1/3) ≤ δ`, where `f` is the Gompertz growth field. This boundary test
does not assert convergence of trajectories starting above `b`. -/
theorem adjusted_growth_nonpos_iff {b : ℝ} (hb : 0 < b) (r K loss δ : ℝ) :
    growth r K loss b - δ * b ≤ 0 ↔ r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) ≤ δ := by
  have h : b ^ (2 / 3 : ℝ) = b ^ (-1 / 3 : ℝ) * b := by
    rw [← Real.rpow_add_one hb.ne']; norm_num
  rw [growth, h, show r * b * Real.log (K / b) - loss * (b ^ (-1 / 3 : ℝ) * b) - δ * b =
      (r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) - δ) * b by ring]
  rw [← sub_nonpos (a := r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ)) (b := δ)]
  conv_lhs => rhs; rw [← zero_mul b]
  exact mul_le_mul_iff_left₀ hb

/-- The early postoperative volume field is `v ↦ r v − κ v^(2/3)`, with value zero at `v = 0`.
Here `r` is the net linear rate and `κ` is the surface-loss coefficient. -/
noncomputable def earlyGrowth (r κ v : ℝ) : ℝ := r * v - κ * v ^ (2 / 3 : ℝ)

/-- Let `x` be a nonnegative forward solution of `x′ = r x − κ x^(2/3)` on `[a,∞)`.
At each `t ≥ a` with `x(t) > 0`, its cube root `u(t) = x(t)^(1/3)` has derivative
`u′(t) = (r u(t) − κ)/3` within `[a,∞)`, a right derivative at `t = a`. -/
theorem earlyGrowth_cubeRoot_derivative {r κ a t : ℝ} {x : ℝ → ℝ}
    (hx : IsForwardVolume (earlyGrowth r κ) a x) (ht : a ≤ t) (hp : 0 < x t) :
    HasDerivWithinAt (fun z ↦ x z ^ (1 / 3 : ℝ)) ((r * x t ^ (1 / 3 : ℝ) - κ) / 3)
      (Ici a) t := by
  have h := ((hx t ht).2).rpow_const (p := (1 / 3 : ℝ)) (Or.inl hp.ne')
  apply h.congr_deriv
  rw [earlyGrowth, show (1 / 3 - 1 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hp.le,
    ← div_eq_mul_inv, div_eq_iff (Real.rpow_pos_of_pos hp _).ne']
  have hpow : x t ^ (1 / 3 : ℝ) * x t ^ (2 / 3 : ℝ) = x t := by
    rw [← Real.rpow_add hp]; norm_num
  linear_combination -(r / 3) * hpow

/-- At elapsed time `t`, the signed cube-root profile is
`(v₀^(1/3) − κ/r) exp(rt/3) + κ/r`. For `r ≠ 0` and `v₀ ≥ 0` this is the affine root
solution for the model with `κ ≥ 0`; the finite-extinction regime uses `κ > 0`.
At `r = 0` the totalized formula is the constant `v₀^(1/3)`, not in general the solution. -/
noncomputable def rootProfile (r κ v₀ t : ℝ) : ℝ :=
  (v₀ ^ (1 / 3 : ℝ) - κ / r) * Real.exp (r * t / 3) + κ / r

/-- At elapsed time zero the root profile is precisely the cube root of the residual. -/
theorem rootProfile_zero (r κ v₀ : ℝ) : rootProfile r κ v₀ 0 = v₀ ^ (1 / 3 : ℝ) := by
  simp [rootProfile]

/-- Suppose `η ≤ 1`, `ε > 0` and `pre ≥ 0`. For `v₀ = (1 − η) pre + ε`, and any `r,κ`,
`(max(0, rootProfile(r,κ,v₀,0)))³ = v₀`. Thus the clipped volume at time zero starts at
the jump residual, not at `ε` or at the fixed point `ε / η` in general. -/
theorem absorbedProfile_resection_zero {η ε pre : ℝ} (hη : η ≤ 1) (hε : 0 < ε)
    (hpre : 0 ≤ pre) (r κ : ℝ) :
    (max 0 (rootProfile r κ (resection η ε pre) 0)) ^ 3 = resection η ε pre := by
  have hres := hε.trans_le (residual_le_resection hη hpre)
  rw [rootProfile_zero, max_eq_right (Real.rpow_nonneg hres.le _),
    ← Real.rpow_mul_natCast hres.le]
  norm_num

/-- `u` is admissible if it is Lebesgue integrable on `[0,T]`, if `0 ≤ u(t) ≤ cap` almost
everywhere on that interval, and if `∫_[0,T] u(t) dt ≤ budget`. The budget need not be
exhausted, and the values at individual endpoints do not affect admissibility. -/
def AdmissibleControl (T cap budget : ℝ) (u : ℝ → ℝ) : Prop :=
  IntegrableOn u (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc 0 cap) ∧
    (∫ t in Icc 0 T, u t) ≤ budget

/-- The periodic sensitivity is `ψ(t) = α + β sin(2πt/τ)` for the model period `τ > 0`.
At `τ = 0`, total division gives the constant value `α`. -/
noncomputable def sensitivity (α β τ t : ℝ) : ℝ := α + β * Real.sin (2 * Real.pi * t / τ)

/-- A controlled state satisfies `x(0) = v₀`, is absolutely continuous between `0` and `T`,
and obeys `x′(t) = −ψ(t) u(t) x(t)` Lebesgue-almost everywhere on `[0,T]`. No profile or
terminal value is assumed. At `T = 0` only the initial value constrains the path. -/
def IsControlledState (T v₀ : ℝ) (ψ u x : ℝ → ℝ) : Prop :=
  x 0 = v₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (-(ψ t * u t) * x t) t

/-- The terminal objective is `v₀ exp(−∫_[0,T] ψ(t)u(t) dt)`, using the Lebesgue integral
on `[0,T]`. It equals `v₀` at `T = 0`. If `ψu` is not integrable on `[0,T]`, the total
Bochner integral is zero and this expression is `v₀`, without an ODE interpretation. -/
noncomputable def terminalVolume (T v₀ : ℝ) (ψ u : ℝ → ℝ) : ℝ :=
  v₀ * Real.exp (-(∫ t in Icc 0 T, ψ t * u t))

/-- For positive initial volume, minimizing the terminal objective reverses the ordering
of the integrated weighted controls. Zero initial volume would not distinguish controls. -/
theorem terminalVolume_le_iff {v₀ : ℝ} (hv : 0 < v₀) (T : ℝ) (ψ u w : ℝ → ℝ) :
    terminalVolume T v₀ ψ u ≤ terminalVolume T v₀ ψ w ↔
      (∫ t in Icc 0 T, ψ t * w t) ≤ ∫ t in Icc 0 T, ψ t * u t := by
  rw [terminalVolume, terminalVolume, mul_le_mul_iff_right₀ hv, Real.exp_le_exp, neg_le_neg_iff]

/-- Suppose `v₀ > 0`, `T ≥ 0`, `cap ≥ 0`, `T cap ≤ budget`, and `ψ` is continuous and
nonnegative on `[0,T]`. The constant control `u(t) = cap` is admissible and minimizes the
terminal objective `v₀ exp(−∫_[0,T] ψ(t)u(t) dt)` over all admissible controls. -/
theorem constantCap_minimizes {T v₀ cap budget : ℝ} (hT : 0 ≤ T) (hv : 0 < v₀)
    (hcap : 0 ≤ cap) (hbudget : T * cap ≤ budget) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc 0 T)) (hψ : ∀ t ∈ Icc 0 T, 0 ≤ ψ t) :
    AdmissibleControl T cap budget (fun _ ↦ cap) ∧ ∀ u, AdmissibleControl T cap budget u →
      terminalVolume T v₀ ψ (fun _ ↦ cap) ≤ terminalVolume T v₀ ψ u := by
  have hi : IntegrableOn (fun _ : ℝ ↦ cap) (Icc 0 T) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hfull : AdmissibleControl T cap budget (fun _ ↦ cap) := by
    refine ⟨hi, Filter.Eventually.of_forall (fun _ ↦ ⟨hcap, le_rfl⟩), ?_⟩
    simpa [setIntegral_const, Real.volume_real_Icc_of_le hT, smul_eq_mul] using hbudget
  refine ⟨hfull, fun u hu ↦ (terminalVolume_le_iff hv _ _ _ _).2 ?_⟩
  apply integral_mono_ae
  · change IntegrableOn (fun t ↦ ψ t * u t) (Icc 0 T)
    simpa only [mul_comm] using hu.1.mul_continuousOn hc isCompact_Icc
  · change IntegrableOn (fun t ↦ ψ t * cap) (Icc 0 T)
    simpa only [mul_comm] using hi.mul_continuousOn hc isCompact_Icc
  · filter_upwards [hu.2.1, ae_restrict_mem (μ := volume) measurableSet_Icc] with t h ht
    exact mul_le_mul_of_nonneg_left h.2 (hψ t ht)

/-- Suppose `v₀ > 0` and the sensitivity is constant, `ψ(t) = α` with `α ≥ 0`.
Any admissible control `u` with `∫_[0,T] u(t) dt = budget` minimizes the terminal objective
`v₀ exp(−∫_[0,T] ψ(t)u(t) dt)` over all admissible controls. Here admissibility means
integrability on `[0,T]`, `0 ≤ u ≤ cap` almost everywhere there, and integral at most `budget`. -/
theorem constantWeight_minimizes {T v₀ cap budget α : ℝ} (hv : 0 < v₀) (hα : 0 ≤ α)
    {u : ℝ → ℝ} (hu : AdmissibleControl T cap budget u) (hspent : (∫ t in Icc 0 T, u t) = budget) :
    AdmissibleControl T cap budget u ∧
      IsMinOn (terminalVolume T v₀ (fun _ ↦ α)) {w | AdmissibleControl T cap budget w} u := by
  refine ⟨hu, fun w hw ↦ (terminalVolume_le_iff hv _ _ _ _).2 ?_⟩
  simp only [integral_const_mul, hspent]
  exact mul_le_mul_of_nonneg_left hw.2.2 hα

end Domains.Biology.CancerGenomics.GompertzSurfaceDynamics
