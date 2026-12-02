/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# High-temperature energy of a quantum oscillator

Fix positive Planck constant `h`, frequency `ν`, and Boltzmann constant `k`. At every positive
absolute temperature `T`, the Planck and zero-point mean energies strictly bracket `k * T`.
Both have the same inverse-temperature correction, `(h * ν) ^ 2 / (12 * k * T)`, and a remainder
of order `T⁻³`. The temperature-independent zero-point shift cancels the limiting energy deficit
and leaves the heat capacity unchanged. The definitions use total real division on all real
arguments; only the positive regime is interpreted physically.

The mean-energy formula is per oscillator, as in P. Ellgen, *Thermodynamics and Chemical
Equilibrium*, §22.6. For the series coefficients, see [NIST DLMF, §24.2](https://dlmf.nist.gov/24.2),
equation 24.2.1 and Table 24.2.1.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp

open Filter Asymptotics Topology Set

/-- Planck's mean energy for a single oscillator without the zero-point term. The physical
parameters `h, ν, k, T` are all positive; this formula extends to all reals by total division. -/
noncomputable def planckOscillatorEnergy (h ν k T : ℝ) : ℝ :=
  h * ν / (Real.exp (h * ν / (k * T)) - 1)

/-- Mean energy including the zero-point shift `h * ν / 2`. The physical parameters `h, ν, k, T`
are all positive; the definition also applies to all reals using the totalized Planck formula. -/
noncomputable def zeroPointOscillatorEnergy (h ν k T : ℝ) : ℝ :=
  planckOscillatorEnergy h ν k T + h * ν / 2

/-- For `h, ν, k, T > 0` the zero-point mean energy equals `hν/2` times the hyperbolic cotangent
of `hν/(2kT)`. The all-real extension of the energy is not assumed physical elsewhere. -/
theorem zeroPointOscillatorEnergy_eq_coth {h ν k T : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) (hT : 0 < T) :
    zeroPointOscillatorEnergy h ν k T = h * ν / 2 *
      (Real.cosh (h * ν / (k * T) / 2) / Real.sinh (h * ν / (k * T) / 2)) := by
  let x := h * ν / (k * T)
  have hx : 0 < x := div_pos (mul_pos hh hν) (mul_pos hk hT)
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hs := Real.sinh_pos_iff.mpr (half_pos hx)
  have hid : Real.exp x * (Real.cosh (x / 2) - Real.sinh (x / 2)) =
      Real.cosh (x / 2) + Real.sinh (x / 2) := by
    rw [Real.cosh_sub_sinh, Real.cosh_add_sinh, ← Real.exp_add]
    congr 1
    ring
  change h * ν / (Real.exp x - 1) + h * ν / 2 = _ * (_ / _)
  change _ = h * ν / 2 * (Real.cosh (x / 2) / Real.sinh (x / 2))
  field_simp [he.ne', hs.ne']
  linear_combination -hid

private theorem sinh_lt_mul_cosh {y : ℝ} (hy : 0 < y) : Real.sinh y < y * Real.cosh y := by
  have mono : StrictMonoOn (fun t => t * Real.cosh t - Real.sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun t ht => ?_
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · rw [interior_Ici, mem_Ioi] at ht
      change 0 < deriv (id * Real.cosh - Real.sinh) t
      rw [(((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).deriv]
      simpa using mul_pos ht (Real.sinh_pos_iff.mpr ht)
  simpa using mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy.le hy

/-- With all four parameters positive, the unshifted and shifted energies lie strictly below
and above `k * T`, respectively. This bracketing is for the physical regime, not all reals. -/
theorem oscillatorEnergy_bracketing {h ν k T : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) (hT : 0 < T) :
    planckOscillatorEnergy h ν k T < k * T ∧ k * T < zeroPointOscillatorEnergy h ν k T := by
  let x := h * ν / (k * T)
  have hc := mul_pos hk hT
  have hx : 0 < x := div_pos (mul_pos hh hν) hc
  have hscale : x * (k * T) = h * ν := div_mul_cancel₀ _ hc.ne'
  constructor
  · change h * ν / (Real.exp x - 1) < k * T
    apply (div_lt_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))).2
    rw [← hscale, mul_comm x]
    exact mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp hx.ne']) hc
  · rw [zeroPointOscillatorEnergy_eq_coth hh hν hk hT]
    change k * T < h * ν / 2 * (Real.cosh (x / 2) / Real.sinh (x / 2))
    rw [← mul_div_assoc, lt_div_iff₀ (Real.sinh_pos_iff.mpr (half_pos hx)), ← hscale]
    calc
      _ < (k * T) * (x / 2 * Real.cosh (x / 2)) :=
        mul_lt_mul_of_pos_left (sinh_lt_mul_cosh (half_pos hx)) hc
      _ = _ := by ring

-- Clearing the denominator lets us use the Taylor estimate for exp itself, even though
-- the totalized quotient x / (exp x - 1) does not take its limiting value at zero.
private theorem scaled_taylor_error {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    |x - (1 - x / 2 + x ^ 2 / 12) * (Real.exp x - 1)| ≤ x ^ 5 := by
  let q := 1 - x / 2 + x ^ 2 / 12
  let p := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
  have ht : |Real.exp x - p| ≤ x ^ 5 / 100 := by
    have h := Real.exp_bound (by rwa [abs_of_pos hx] : |x| ≤ 1) (n := 5) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos hx] at h
    convert h using 2
    ring
  have hq : |q| ≤ 1 := by
    apply abs_le.mpr
    dsimp [q]
    constructor <;> nlinarith [sq_nonneg x, mul_nonneg hx.le (sub_nonneg.mpr h1)]
  have hid : x - q * (Real.exp x - 1) = x ^ 5 * (2 - x) / 288 - q * (Real.exp x - p) := by
    dsimp [p, q]
    ring
  change |x - q * (Real.exp x - 1)| ≤ x ^ 5
  rw [hid]
  calc
    _ ≤ |x ^ 5 * (2 - x) / 288| + |q * (Real.exp x - p)| := abs_sub _ _
    _ ≤ x ^ 5 * (2 - x) / 288 + 1 * (x ^ 5 / 100) := by
      have : 0 ≤ 2 - x := by linarith
      rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 5 * (2 - x) / 288), abs_mul]
      exact add_le_add_right (mul_le_mul hq ht (abs_nonneg _) zero_le_one) _
    _ ≤ x ^ 5 := by nlinarith [pow_nonneg hx.le 5, pow_nonneg hx.le 6]

private theorem planck_factor_error {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    |x / (Real.exp x - 1) - (1 - x / 2 + x ^ 2 / 12)| ≤ x ^ 4 := by
  have he : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hd := hx.trans_le he
  rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm (Real.exp x - 1)]
  calc
    _ ≤ x ^ 5 := scaled_taylor_error hx h1
    _ = x ^ 4 * x := pow_succ x 4
    _ ≤ _ := mul_le_mul_of_nonneg_left he (pow_nonneg hx.le 4)

/-- With fixed positive `h, ν, k`, the all-real Planck formula has this expansion as `T → +∞`,
hence eventually at physical temperatures `T > 0`. The error after the `1/T` term is `O(T⁻³)`. -/
theorem planckOscillatorEnergy_expansion {h ν k : ℝ} (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) :
    (fun T => planckOscillatorEnergy h ν k T - (k * T - h * ν / 2 + (h * ν) ^ 2 / (12 * k * T)))
      =O[atTop] (fun T : ℝ => (T ^ 3)⁻¹) := by
  apply IsBigO.of_bound ((h * ν) ^ 4 / k ^ 3)
  filter_upwards [eventually_gt_atTop (h * ν / k)] with T hT
  have hT₀ := (div_pos (mul_pos hh hν) hk).trans hT
  have hc := mul_pos hk hT₀
  let x := h * ν / (k * T)
  have hx : 0 < x := div_pos (mul_pos hh hν) hc
  have h1 : x ≤ 1 := (div_le_iff₀ hc).mpr (by linarith [(div_lt_iff₀ hk).mp hT])
  have hid : planckOscillatorEnergy h ν k T - (k * T - h * ν / 2 + (h * ν) ^ 2 / (12 * k * T)) =
      k * T * (x / (Real.exp x - 1) - (1 - x / 2 + x ^ 2 / 12)) := by
    unfold planckOscillatorEnergy
    change h * ν / (Real.exp x - 1) - _ = _
    generalize Real.exp x - 1 = d
    dsimp [x]
    field_simp
  simp only [Real.norm_eq_abs, hid, abs_mul, abs_of_pos hc,
    abs_of_pos (inv_pos.mpr (pow_pos hT₀ 3))]
  calc
    _ ≤ k * T * x ^ 4 := mul_le_mul_of_nonneg_left (planck_factor_error hx h1) hc.le
    _ = _ := by dsimp [x]; field_simp

/-- With fixed `h, ν, k > 0`, the zero-point shift cancels the constant term in the all-real
energy formula. As `T → +∞` through eventually positive temperatures its error is `O(T⁻³)`. -/
theorem zeroPointOscillatorEnergy_expansion {h ν k : ℝ} (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) :
    (fun T => zeroPointOscillatorEnergy h ν k T - (k * T + (h * ν) ^ 2 / (12 * k * T)))
      =O[atTop] (fun T : ℝ => (T ^ 3)⁻¹) := by
  refine (planckOscillatorEnergy_expansion hh hν hk).congr_left fun T => ?_
  dsimp [zeroPointOscillatorEnergy]
  ring

/-- For fixed `h, ν, k > 0`, the excess of the zero-point energy over `k * T` tends to zero as
`T → +∞`. The formula is total on the reals, but this limit concerns physical temperatures. -/
theorem tendsto_zeroPointOscillatorEnergy_sub_classical {h ν k : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) :
    Tendsto (fun T => zeroPointOscillatorEnergy h ν k T - k * T) atTop (𝓝 0) := by
  have hr := (zeroPointOscillatorEnergy_expansion hh hν hk).trans_tendsto
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0)))
  have hc : Tendsto (fun T : ℝ => (h * ν) ^ 2 / (12 * k * T)) atTop (𝓝 0) := by
    have hc' := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((h * ν) ^ 2 / (12 * k))
    rw [mul_zero] at hc'
    exact hc'.congr (fun T => by simp only [← div_eq_mul_inv, div_div])
  convert hr.add hc using 1
  · ext T
    ring
  · simp

/-- For fixed `h, ν, k > 0`, the Planck energy minus `k * T` tends to `-(h * ν / 2)` as
`T → +∞`. Only the eventually positive temperatures of the all-real formula occur in this limit. -/
theorem tendsto_planckOscillatorEnergy_sub_classical {h ν k : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) :
    Tendsto (fun T => planckOscillatorEnergy h ν k T - k * T) atTop (𝓝 (-(h * ν / 2))) := by
  have hz := (tendsto_zeroPointOscillatorEnergy_sub_classical hh hν hk).sub_const (h * ν / 2)
  rw [zero_sub] at hz
  exact hz.congr (fun T => by dsimp [zeroPointOscillatorEnergy]; ring)

/-- For `h, ν, k, T > 0`, adding the temperature-independent zero-point shift preserves the
heat capacity at fixed frequency. Both all-real energy functions are differentiable here;
no physical interpretation of their derivatives outside the positive regime is needed. -/
theorem deriv_zeroPointOscillatorEnergy {h ν k T : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) (hT : 0 < T) :
    deriv (zeroPointOscillatorEnergy h ν k) T = deriv (planckOscillatorEnergy h ν k) T := by
  have hc := mul_pos hk hT
  have hx := div_pos (mul_pos hh hν) hc
  have hd : DifferentiableAt ℝ (planckOscillatorEnergy h ν k) T := by
    unfold planckOscillatorEnergy
    exact (differentiableAt_const _).div
      (((differentiableAt_const _).div ((differentiableAt_const k).mul differentiableAt_id)
        hc.ne').exp.sub (differentiableAt_const 1)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  exact (hd.hasDerivAt.add_const (h * ν / 2)).deriv

end Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp
