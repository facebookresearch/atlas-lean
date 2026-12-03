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

namespace Domains.Biology.CancerGenomics.GompertzSurfaceLoss

/-- A nonnegative solution of the autonomous volume equation on `[a,∞)`. Its derivative is
one-sided at the initial time. Absorption is not built into this predicate. -/
def IsForwardVolume (f : ℝ → ℝ) (a : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici a, 0 ≤ x t ∧ HasDerivWithinAt x (f (x t)) (Ici a) t

/-- The growth field per unit surface factor at a positive volume. -/
noncomputable def surfaceRate (r K loss v : ℝ) : ℝ := r * v ^ (1 / 3 : ℝ) * Real.log (K / v) - loss

/-- On positive volumes the surface factor times the surface rate is the original field. -/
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

/-- A single small-volume interval works for both the surface-rate and drift inequalities. -/
theorem small_volume_drift (r : ℝ) {K loss : ℝ} (hK : 0 < K) (hloss : 0 < loss) :
    ∃ d > 0, ∀ v ∈ Ioo 0 d, surfaceRate r K loss v ≤ -loss / 2 ∧
      growth r K loss v ≤ -(loss / 2) * v ^ (2 / 3 : ℝ) := by
  have h := (surfaceRate_tendsto_zero_right r loss hK).eventually_lt_const
    (show -loss < -loss / 2 by linarith)
  obtain ⟨d, hd, hdv⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
  refine ⟨d, hd, fun v hv ↦ ⟨(hdv hv).le, ?_⟩⟩
  rw [growth_eq_surface_mul hv.1, mul_comm, ← neg_div]
  exact mul_le_mul_of_nonneg_right (hdv hv).le (Real.rpow_nonneg hv.1.le _)

/-- At a positive boundary the upper-barrier condition is exactly the sign of the growth
field with the extra linear loss. It is not a convergence criterion for starts above it. -/
theorem adjusted_growth_nonpos_iff {b : ℝ} (hb : 0 < b) (r K loss δ : ℝ) :
    growth r K loss b - δ * b ≤ 0 ↔ r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) ≤ δ := by
  have h : b ^ (2 / 3 : ℝ) = b ^ (-1 / 3 : ℝ) * b := by
    rw [← Real.rpow_add_one hb.ne']; norm_num
  rw [growth, h, show r * b * Real.log (K / b) - loss * (b ^ (-1 / 3 : ℝ) * b) - δ * b =
      (r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) - δ) * b by ring]
  rw [← sub_nonpos (a := r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ)) (b := δ)]
  conv_lhs => rhs; rw [← zero_mul b]
  exact mul_le_mul_iff_left₀ hb

/-- The early postoperative field has a constant net linear rate, not a logarithmic one. -/
noncomputable def earlyGrowth (r κ v : ℝ) : ℝ := r * v - κ * v ^ (2 / 3 : ℝ)

/-- On a positive part of a forward solution, the cube root satisfies the affine equation
`u' = (r u - κ)/3`. There is no differentiation of a fractional power at extinction. -/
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

/-- For `r ≠ 0` and nonnegative initial volume, this is the signed solution in cube-root
coordinates at elapsed time `t`. When its sign becomes negative its cube is no longer a
volume. Table 1 of Roy allows `κ = 0`; at zero loss a positive volume never reaches zero in
finite time. The finite-extinction formula uses `κ > 0`. At `r = 0` this total expression
is not the solution of the affine cube-root equation in general. -/
noncomputable def rootProfile (r κ v₀ t : ℝ) : ℝ :=
  (v₀ ^ (1 / 3 : ℝ) - κ / r) * Real.exp (r * t / 3) + κ / r

/-- At elapsed time zero the root profile is precisely the cube root of the residual. -/
theorem rootProfile_zero (r κ v₀ : ℝ) : rootProfile r κ v₀ 0 = v₀ ^ (1 / 3 : ℝ) := by
  simp [rootProfile]

/-- At the model jump, the absorbed formula starts at the actual affine residual, not at
`ε` or at `ε / η`. -/
theorem absorbedProfile_resection_zero {η ε pre : ℝ} (hη : η ≤ 1) (hε : 0 < ε)
    (hpre : 0 ≤ pre) (r κ : ℝ) :
    (max 0 (rootProfile r κ (resection η ε pre) 0)) ^ 3 = resection η ε pre := by
  have hres := hε.trans_le (residual_le_resection hη hpre)
  rw [rootProfile_zero, max_eq_right (Real.rpow_nonneg hres.le _),
    ← Real.rpow_mul_natCast hres.le]
  norm_num

/-- A bounded measurable control on `[0,T]` with an upper bound (not an equality) on its
Lebesgue integral. Controls that differ on a null set on the interval are equivalent. -/
def AdmissibleControl (T cap budget : ℝ) (u : ℝ → ℝ) : Prop :=
  IntegrableOn u (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc 0 cap) ∧
    (∫ t in Icc 0 T, u t) ≤ budget

/-- Periodic sensitivity in the model, with period `τ > 0`. -/
noncomputable def sensitivity (α β τ t : ℝ) : ℝ := α + β * Real.sin (2 * Real.pi * t / τ)

/-- An actual trajectory of the controlled equation on `[0,T]`, with the specified initial
value. Its differential equation holds almost everywhere; no explicit profile or terminal
objective is assumed in this predicate. -/
def IsControlledState (T v₀ : ℝ) (ψ u x : ℝ → ℝ) : Prop :=
  x 0 = v₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (-(ψ t * u t) * x t) t

/-- Terminal objective obtained by integrating the multiplicative state equation. -/
noncomputable def terminalVolume (T v₀ : ℝ) (ψ u : ℝ → ℝ) : ℝ :=
  v₀ * Real.exp (-(∫ t in Icc 0 T, ψ t * u t))

/-- For positive initial volume, minimizing the terminal objective reverses the ordering
of the integrated weighted controls. Zero initial volume would not distinguish controls. -/
theorem terminalVolume_le_iff {v₀ : ℝ} (hv : 0 < v₀) (T : ℝ) (ψ u w : ℝ → ℝ) :
    terminalVolume T v₀ ψ u ≤ terminalVolume T v₀ ψ w ↔
      (∫ t in Icc 0 T, ψ t * w t) ≤ ∫ t in Icc 0 T, ψ t * u t := by
  rw [terminalVolume, terminalVolume, mul_le_mul_iff_right₀ hv, Real.exp_le_exp, neg_le_neg_iff]

/-- If the budget covers the entire interval at the upper bound, the constant maximal control
is a minimizer for any nonnegative continuous sensitivity. This does not assert uniqueness
on a set where sensitivity vanishes. -/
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

/-- With constant nonnegative sensitivity, every admissible control spending the budget is a
minimizer, including intermediate-valued controls. -/
theorem constantWeight_minimizes {T v₀ cap budget α : ℝ} (hv : 0 < v₀) (hα : 0 ≤ α)
    {u : ℝ → ℝ} (hu : AdmissibleControl T cap budget u) (hspent : (∫ t in Icc 0 T, u t) = budget) :
    AdmissibleControl T cap budget u ∧
      IsMinOn (terminalVolume T v₀ (fun _ ↦ α)) {w | AdmissibleControl T cap budget w} u := by
  refine ⟨hu, fun w hw ↦ (terminalVolume_le_iff hv _ _ _ _).2 ?_⟩
  simp only [integral_const_mul, hspent]
  exact mul_le_mul_of_nonneg_left hw.2.2 hα

end Domains.Biology.CancerGenomics.GompertzSurfaceLoss
