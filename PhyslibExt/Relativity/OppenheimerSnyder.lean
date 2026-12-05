/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surface clocks in Oppenheimer–Snyder collapse

The surface of a marginally bound homogeneous dust ball crosses its gravitational radius in
finite comoving proper time but at divergent exterior Schwarzschild time.

## i. Overview

Use geometric units, positive mass `M`, and an arbitrary proper time `C` for the end of
collapse. On the physical branch `τ < C`, the dimensionless parameter `x = √(r / (2M))`
satisfies `x³ = 3(C - τ)/(4M)`. This is the contracting, spatially flat dust solution,
not collapse from rest at a finite radius. The exterior clock formulas apply only for `x > 1`.
They are scalar consequences of the explicit solution, not a construction of a glued spacetime.

## ii. Key results

The surface crosses `r = 2M` at `C - 4M/3`. Its exterior Schwarzschild time and the
retarded-time frequency ratio diverge on approach from outside.

## iii. Table of contents

- A. The comoving surface trajectory
- B. Exterior Schwarzschild time and outgoing signals

## iv. References

J. R. Oppenheimer and H. Snyder, “On Continued Gravitational Contraction”,
*Physical Review* **56** (1939), 455–459, Section II, equations (23), (26), (27), (32),
(35) and (36). https://doi.org/10.1103/PhysRev.56.455
-/

open Filter Set Topology

namespace OppenheimerSnyder

/-! ## A. The comoving surface trajectory -/

/-- With `q = 3(C - τ)/(4M)`, the surface parameter is the real power `x = q^(1/3)`.
For `M > 0` and `τ < C` this is the positive cube root; it is zero at `τ = C` or `M = 0`
(the quotient defining `q` is then zero).
For `q < 0`, Mathlib's real power gives `|q|^(1/3) cos(π/3) = |q|^(1/3)/2`,
not a signed cube root or a continuation of the contracting surface. -/
@[expose] public noncomputable def surfaceParameter (M C τ : ℝ) : ℝ :=
  (3 * (C - τ) / (4 * M)) ^ (3 : ℝ)⁻¹

/-- The surface radius is `r = 2M x²`, with `x = surfaceParameter M C τ`. For `M > 0` it is
the areal radius before collapse (`τ < C`); its defined value at `τ = C` is exactly zero.
For `τ > C` the same expression uses the negative-base real-power convention for `x`;
its value is not a post-collapse trajectory. -/
@[expose] public noncomputable def surfaceRadius (M C τ : ℝ) : ℝ :=
  2 * M * surfaceParameter M C τ ^ 2

private lemma parameter_cube {M C τ : ℝ} (hM : 0 < M) (hτ : τ ≤ C) :
    surfaceParameter M C τ ^ 3 = 3 * (C - τ) / (4 * M) := by
  apply Real.rpow_inv_natCast_pow (n := 3) _ (by decide)
  positivity [sub_nonneg.mpr hτ]

private lemma parameter_crossing {M : ℝ} (hM : 0 < M) (C : ℝ) :
    surfaceParameter M C (C - 4 * M / 3) = 1 := by
  unfold surfaceParameter
  rw [show 3 * (C - (C - 4 * M / 3)) / (4 * M) = 1 by field_simp; ring, Real.one_rpow]

private lemma parameter_strictAnti {M : ℝ} (hM : 0 < M) (C : ℝ) :
    StrictAntiOn (surfaceParameter M C) (Iic C) := by
  intro a _ b hb hab
  apply Real.rpow_lt_rpow _ _ (by norm_num)
  · change 0 ≤ 3 * (C - b) / (4 * M)
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb)) (by positivity)
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- For `M > 0` and `R ≥ 0`, setting `C = (4M/3) (√(R/(2M)))³` gives surface radius `R`
at proper time zero. -/
public lemma surfaceRadius_initial {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) :
    surfaceRadius M (4 * M / 3 * Real.sqrt (R / (2 * M)) ^ 3) 0 = R := by
  have hs := Real.sq_sqrt (div_nonneg hR (by positivity : 0 ≤ 2 * M))
  unfold surfaceRadius surfaceParameter
  have hc : (Real.sqrt (R / (2 * M)) ^ 3) ^ (3 : ℝ)⁻¹ = Real.sqrt (R / (2 * M)) :=
    Real.pow_rpow_inv_natCast (n := 3) (Real.sqrt_nonneg _) (by decide)
  rw [show 3 * (4 * M / 3 * Real.sqrt (R / (2 * M)) ^ 3 - 0) / (4 * M) =
      Real.sqrt (R / (2 * M)) ^ 3 by field_simp; ring, hc, hs]
  field_simp

/-- For positive mass `M` and any collapse time `C`, the surface radius is strictly decreasing
on all proper times `τ ≤ C`, including the endpoint `τ = C`. -/
public lemma strictAntiOn_surfaceRadius {M : ℝ} (hM : 0 < M) (C : ℝ) :
    StrictAntiOn (surfaceRadius M C) (Iic C) := by
  intro a ha b hb hab
  have hb' : 0 ≤ surfaceParameter M C b := Real.rpow_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb)) (by positivity)) _
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (parameter_strictAnti hM C ha hb hab) hb'
    (by decide : (2 : ℕ) ≠ 0)) (by positivity)

/-- For `M > 0` the radius equals `2M` at proper time `C - 4M/3`. For every `τ ≤ C`,
the radius exceeds `2M` if and only if `τ < C - 4M/3`. -/
public theorem surface_crossing {M : ℝ} (hM : 0 < M) (C : ℝ) :
    surfaceRadius M C (C - 4 * M / 3) = 2 * M ∧
      ∀ τ ≤ C, (2 * M < surfaceRadius M C τ ↔ τ < C - 4 * M / 3) := by
  have hH : C - 4 * M / 3 ∈ Iic C := by change _ ≤ _; linarith
  have hr : surfaceRadius M C (C - 4 * M / 3) = 2 * M := by
    simp [surfaceRadius, parameter_crossing hM]
  exact ⟨hr, fun τ hτ => hr ▸ (strictAntiOn_surfaceRadius hM C).lt_iff_gt hH hτ⟩

/-- The areal radius tends to zero as the proper time tends to the finite collapse time
from below. No spacetime event at the singular endpoint is required. -/
public theorem tendsto_surfaceRadius_collapse (M C : ℝ) :
    Tendsto (surfaceRadius M C) (𝓝[<] C) (𝓝 0) := by
  have h : Continuous (surfaceRadius M C) := by unfold surfaceRadius surfaceParameter; fun_prop
  simpa [surfaceRadius, surfaceParameter] using h.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio C) (a := C))

private lemma continuous_parameter (M C : ℝ) : Continuous (surfaceParameter M C) := by
  unfold surfaceParameter
  fun_prop

private lemma parameter_exterior {M C : ℝ} (hM : 0 < M) :
    Tendsto (surfaceParameter M C) (𝓝[<] (C - 4 * M / 3)) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [← parameter_crossing hM C]
    exact (continuous_parameter M C).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    change τ < C - 4 * M / 3 at hτ
    rw [Set.mem_Ioi, ← parameter_crossing hM C]
    exact parameter_strictAnti hM C (by change τ ≤ C; linarith)
      (by change C - 4 * M / 3 ≤ C; linarith) hτ

private lemma hasDerivAt_parameter {M C τ : ℝ} (hM : 0 < M) (hτ : τ < C) :
    HasDerivAt (surfaceParameter M C) (-1 / (4 * M * surfaceParameter M C τ ^ 2)) τ := by
  have hb : 0 < 3 * (C - τ) / (4 * M) := by positivity [sub_pos.mpr hτ]
  have hx : 0 < surfaceParameter M C τ := Real.rpow_pos_of_pos hb _
  have hlin := (((hasDerivAt_id τ).const_sub C).const_mul 3).div_const (4 * M)
  have hd := hlin.rpow_const (p := (3 : ℝ)⁻¹) (Or.inl hb.ne')
  change HasDerivAt (surfaceParameter M C) _ τ at hd
  have hc := (hd.pow 3).congr_of_eventuallyEq (f₁ := fun t => 3 * (C - t) / (4 * M)) (by
    filter_upwards [gt_mem_nhds hτ] with t ht using (parameter_cube hM ht.le).symm)
  have he := hc.unique hlin
  convert hd using 1
  field_simp [ne_of_gt hM, ne_of_gt hx] at he ⊢
  linarith

/-- For mass `M > 0` and proper time `τ < C`, the surface's areal velocity is `-1/x`,
where `x = surfaceParameter M C τ = √(r/(2M))` on this branch. -/
public theorem hasDerivAt_surfaceRadius {M C τ : ℝ} (hM : 0 < M) (hτ : τ < C) :
    HasDerivAt (surfaceRadius M C) (-1 / surfaceParameter M C τ) τ := by
  have hx : 0 < surfaceParameter M C τ := Real.rpow_pos_of_pos
    (by positivity [sub_pos.mpr hτ]) _
  convert ((hasDerivAt_parameter hM hτ).pow 2).const_mul (2 * M) using 1
  · rfl
  · norm_num
    field_simp
    ring

/-! ## B. Exterior Schwarzschild time and outgoing signals -/

/-- For `M > 0` and `τ < C - 4M/3`, set `x = surfaceParameter M C τ`; then `x > 1`.
The exterior Schwarzschild time is `τ - 4M x + 2M log((x+1)/(x-1))`, up to an additive
constant. The expression is
total: for `0 ≤ x < 1` the logarithm is `log((x+1)/(1-x))`; at `x = 1` division by zero and
`Real.log 0` both give zero, so the defined value is `τ - 4M`. Neither is an exterior clock
reading. The one-sided physical limit at the crossing is infinite. -/
@[expose] public noncomputable def schwarzschildTime (M C τ : ℝ) : ℝ :=
  let x := surfaceParameter M C τ
  τ - 4 * M * x + 2 * M * Real.log ((x + 1) / (x - 1))

/-- If `M > 0` and `τ < C - 4M/3`, the surface radius `r` exceeds `2M`. The arrival time
of an outgoing radial signal in retarded coordinates is
`u = schwarzschildTime M C τ - r - 2M log(r/(2M) - 1)`, up to the same time origin.
For `0 ≤ r < 2M` the total expression instead uses `log(1 - r/(2M))`; at `r = 2M`
it subtracts just `2M` from `schwarzschildTime M C τ` since `Real.log 0 = 0`.
These values at and below `2M` do not describe outgoing signals received at infinity. -/
@[expose] public noncomputable def retardedTime (M C τ : ℝ) : ℝ :=
  let r := surfaceRadius M C τ
  schwarzschildTime M C τ - (r + 2 * M * Real.log (r / (2 * M) - 1))

private lemma tendsto_div_gap {α : Type*} {l : Filter α} {x : α → ℝ}
    (hx : Tendsto x l (𝓝[>] 1)) {y : α → ℝ} {a : ℝ} (ha : 0 < a)
    (hy : Tendsto y l (𝓝 a)) : Tendsto (fun t => y t / (x t - 1)) l atTop := by
  obtain ⟨hx, hpos⟩ := tendsto_nhdsWithin_iff.mp hx
  have hz : Tendsto (fun t => x t - 1) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.sub_const 1, ?_⟩
    filter_upwards [hpos] with t ht using sub_pos.mpr ht
  simpa only [div_eq_mul_inv, Pi.inv_apply] using hy.pos_mul_atTop ha hz.inv_tendsto_nhdsGT_zero

/-- For `M > 0` the exterior Schwarzschild clock tends to positive infinity as emission
proper time `τ` approaches `C - 4M/3` from below. -/
public theorem tendsto_schwarzschildTime_crossing {M : ℝ} (hM : 0 < M) (C : ℝ) :
    Tendsto (schwarzschildTime M C) (𝓝[<] (C - 4 * M / 3)) atTop := by
  have hx := parameter_exterior (C := C) hM
  have h := (tendsto_nhdsWithin_iff.mp hx).1
  have hlog := Real.tendsto_log_atTop.comp (tendsto_div_gap hx (by norm_num : (0:ℝ) < 1 + 1)
    (h.add_const 1))
  exact ((tendsto_id.mono_left nhdsWithin_le_nhds).sub (h.const_mul (4 * M))).add_atTop
    (hlog.const_mul_atTop (by positivity))

private lemma one_lt_parameter {M C τ : ℝ} (hM : 0 < M) (hτ : τ < C - 4 * M / 3) :
    1 < surfaceParameter M C τ := by
  rw [← parameter_crossing hM C]
  exact parameter_strictAnti hM C (by change τ ≤ C; linarith)
    (by change C - 4 * M / 3 ≤ C; linarith) hτ

private lemma retarded_eq {M C τ : ℝ} (hM : 0 < M) (hτ : τ < C - 4 * M / 3) :
    retardedTime M C τ = τ - 4 * M * surfaceParameter M C τ - surfaceRadius M C τ -
      4 * M * Real.log (surfaceParameter M C τ - 1) := by
  let x := surfaceParameter M C τ
  have hx : 1 < x := one_lt_parameter hM hτ
  have hp : x + 1 ≠ 0 := by linarith
  have hn : x - 1 ≠ 0 := by linarith
  unfold retardedTime schwarzschildTime surfaceRadius
  change τ - 4*M*x + 2*M*Real.log ((x+1)/(x-1)) -
    (2*M*x^2 + 2*M*Real.log (2*M*x^2/(2*M)-1)) = _
  rw [show 2*M*x^2/(2*M)-1 = (x+1)*(x-1) by field_simp; ring,
    Real.log_mul hp hn, Real.log_div hp hn]
  change _ = τ - 4*M*x - 2*M*x^2 - 4*M*Real.log (x-1)
  ring

/-- For `M > 0` and `τ < C - 4M/3`, the derivative of arrival retarded time with respect to
emission proper time is `x/(x-1)`, where `x = surfaceParameter M C τ > 1`. This is the
emitted-to-received frequency ratio at infinity for a radially outgoing surface signal. -/
public theorem hasDerivAt_retardedTime {M C τ : ℝ} (hM : 0 < M) (hτ : τ < C - 4 * M / 3) :
    HasDerivAt (retardedTime M C) (surfaceParameter M C τ / (surfaceParameter M C τ - 1)) τ := by
  have ht : τ < C := by linarith
  have hx := one_lt_parameter hM hτ
  have hd := hasDerivAt_parameter hM ht
  have hl := (hd.sub_const 1).log (by change surfaceParameter M C τ - 1 ≠ 0; linarith)
  have hu := (((hasDerivAt_id τ).sub (hd.const_mul (4 * M))).sub
    (hasDerivAt_surfaceRadius hM ht)).sub (hl.const_mul (4 * M))
  apply (hu.congr_of_eventuallyEq (f₁ := retardedTime M C) (by
    filter_upwards [gt_mem_nhds hτ] with t ht using retarded_eq hM ht)).congr_deriv
  change 1 - 4*M*(-1/(4*M*surfaceParameter M C τ^2)) - (-1/surfaceParameter M C τ) -
    4*M*((-1/(4*M*surfaceParameter M C τ^2))/(surfaceParameter M C τ-1)) = _
  field_simp [show surfaceParameter M C τ - 1 ≠ 0 by linarith,
    show surfaceParameter M C τ ≠ 0 by linarith]
  ring

/-- For `M > 0`, the emitted-to-received frequency ratio at infinity of radially outgoing
surface light tends to positive infinity as `τ` approaches `C - 4M/3` from below. -/
public theorem tendsto_surfaceRedshift_crossing {M : ℝ} (hM : 0 < M) (C : ℝ) :
    Tendsto (deriv (retardedTime M C)) (𝓝[<] (C - 4 * M / 3)) atTop := by
  have hx := parameter_exterior (C := C) hM
  apply (tendsto_div_gap hx zero_lt_one (tendsto_nhdsWithin_iff.mp hx).1).congr'
  filter_upwards [self_mem_nhdsWithin] with τ ht using (hasDerivAt_retardedTime hM ht).deriv.symm

private lemma log_redshift_rate {M C τ : ℝ} (hM : 0 < M) (ht : τ < C - 4 * M / 3) :
    deriv (fun t => Real.log (deriv (retardedTime M C) t)) τ / deriv (retardedTime M C) τ =
      1 / (4 * M * surfaceParameter M C τ ^ 4) := by
  let x := surfaceParameter M C τ
  have hx : 1 < x := one_lt_parameter hM ht
  have hx0 : x ≠ 0 := by linarith
  have hn : x - 1 ≠ 0 := by linarith
  have hd := hasDerivAt_parameter hM (C := C) (show τ < C by linarith)
  have hq := hd.div (hd.sub_const 1) hn
  have hl := hq.log (div_ne_zero hx0 hn)
  have he : (fun t => Real.log (deriv (retardedTime M C) t)) =ᶠ[𝓝 τ]
      fun t => Real.log (surfaceParameter M C t / (surfaceParameter M C t - 1)) := by
    filter_upwards [gt_mem_nhds ht] with t hlt using
      congrArg Real.log (hasDerivAt_retardedTime hM hlt).deriv
  simp only [Pi.div_apply] at hl
  rw [he.deriv_eq, hl.deriv, (hasDerivAt_retardedTime hM ht).deriv]
  change (((-1/(4*M*x^2))*(x-1)-x*(-1/(4*M*x^2)))/(x-1)^2/(x/(x-1))) /
    (x/(x-1)) = 1/(4*M*x^4)
  field_simp
  ring

/-- For `M > 0`, as `τ` approaches `C - 4M/3` from below, the logarithmic growth rate of
the frequency ratio at infinity per unit arrival retarded time tends to `1/(4M)`. Both
derivatives in the quotient are taken with respect to emission proper time `τ`. -/
public theorem tendsto_log_redshift_rate {M : ℝ} (hM : 0 < M) (C : ℝ) :
    Tendsto (fun τ => deriv (fun t => Real.log (deriv (retardedTime M C) t)) τ /
      deriv (retardedTime M C) τ) (𝓝[<] (C - 4 * M / 3)) (𝓝 (1 / (4 * M))) := by
  have hx := (tendsto_nhdsWithin_iff.mp (parameter_exterior (C := C) hM)).1
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.div ((hx.pow 4).const_mul (4 * M))
    (by positivity)
  apply (by simpa only [Pi.div_def, one_pow, mul_one] using h :
    Tendsto (fun t => 1 / (4 * M * surfaceParameter M C t ^ 4))
    (𝓝[<] (C - 4 * M / 3)) (𝓝 (1 / (4 * M)))).congr'
  filter_upwards [self_mem_nhdsWithin] with τ ht using (log_redshift_rate hM ht).symm

end OppenheimerSnyder
