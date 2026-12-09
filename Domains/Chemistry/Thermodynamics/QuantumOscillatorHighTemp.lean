/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Analysis.SpecialFunctions.ExpSubOneMittagLeffler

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

/-- For a single oscillator without the zero-point term, Planck's mean energy is
`hν / (exp(hν/(kT)) - 1)`. The physical parameters `h, ν, k, T` are all positive;
total real division defines the expression for all real arguments. -/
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

/-- For fixed `h, ν, k > 0`, the Planck energy equals `kT - hν/2 + (hν)²/(12kT) + O(T⁻³)`
as `T → +∞`. The formula is defined on all reals; the limit uses physical temperatures `T > 0`. -/
theorem planckOscillatorEnergy_expansion {h ν k : ℝ} (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) :
    (fun T => planckOscillatorEnergy h ν k T - (k * T - h * ν / 2 + (h * ν) ^ 2 / (12 * k * T)))
      =O[atTop] (fun T : ℝ => (T ^ 3)⁻¹) := by
  obtain ⟨C, _, hC⟩ := MetaMathlibExt.abs_one_div_exp_sub_one_sub_laurent_le 1
  apply IsBigO.of_bound (h * ν * C * (h * ν / k) ^ 3)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  let x := h * ν / (k * T)
  have ha := mul_pos hh hν
  have hx : 0 < x := div_pos ha (mul_pos hk hT)
  have hb := hC x hx.ne'
  norm_num [bernoulli_two, Nat.factorial, abs_of_pos hx] at hb
  have hid : planckOscillatorEnergy h ν k T - (k * T - h * ν / 2 + (h * ν) ^ 2 / (12 * k * T)) =
      h * ν * (1 / (Real.exp x - 1) - 1 / x + 1 / 2 - 1 / 12 * x) := by
    unfold planckOscillatorEnergy
    change h * ν / (Real.exp x - 1) - _ = _
    generalize Real.exp x - 1 = d
    dsimp [x]
    field_simp
    ring
  simp only [Real.norm_eq_abs, hid, abs_mul, abs_of_pos ha,
    abs_of_pos (inv_pos.mpr (pow_pos hT 3))]
  calc
    _ ≤ h * ν * (C * x ^ 3) := mul_le_mul_of_nonneg_left (by convert hb using 2; ring) ha.le
    _ = _ := by dsimp [x]; ring

/-- For fixed `h, ν, k > 0`, the zero-point energy equals `kT + (hν)²/(12kT) + O(T⁻³)` as
`T → +∞`. The formula is defined on all reals; the limit uses physical temperatures `T > 0`. -/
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
    DifferentiableAt ℝ (planckOscillatorEnergy h ν k) T ∧
    DifferentiableAt ℝ (zeroPointOscillatorEnergy h ν k) T ∧
    deriv (zeroPointOscillatorEnergy h ν k) T = deriv (planckOscillatorEnergy h ν k) T := by
  have hc := mul_pos hk hT
  have hx := div_pos (mul_pos hh hν) hc
  have hd : DifferentiableAt ℝ (planckOscillatorEnergy h ν k) T := by
    unfold planckOscillatorEnergy
    exact (differentiableAt_const _).div
      (((differentiableAt_const _).div ((differentiableAt_const k).mul differentiableAt_id)
        hc.ne').exp.sub (differentiableAt_const 1)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  have hz := hd.hasDerivAt.add_const (h * ν / 2)
  exact ⟨hd, hz.differentiableAt, hz.deriv⟩

/-- **High-temperature limit of an oscillator with zero-point energy.**
Fix positive Planck constant $h$, frequency $\nu$, and Boltzmann constant $k$. At temperature
$T\gt 0$, write $x=h\nu/(kT)$, $P(T)=h\nu/(e^x-1)$ for the Planck energy, and
$Z(T)=P(T)+h\nu/2$ for the energy including the zero-point term. Then
$Z(T)=(h\nu/2)\coth(x/2)$ and $P(T)\lt kT\lt Z(T)$. As $T\to+\infty$,
$P(T)=kT-h\nu/2+(h\nu)^2/(12kT)+O(T^{-3})$ and $Z(T)=kT+(h\nu)^2/(12kT)+O(T^{-3})$.
In particular, $P(T)-kT\to-h\nu/2$, whereas $Z(T)-kT\to0$. At every positive temperature both
energies are differentiable and $P'(T)=Z'(T)$, so the zero-point shift does not change the heat
capacity at fixed frequency. The energy formulas use total real division; only positive
temperatures are interpreted physically.

Formula sources: the oscillator partition function and mean energy with zero-point energy are
P. Ellgen, Thermodynamics and Chemical Equilibrium, LibreTexts, §22.6 (per-mode energies; divide
the crystal energy by `3 * N`); the `1 / 12` coefficient comes from the Bernoulli generating
function, NIST DLMF §24.2 equation 24.2.1 and Table 24.2.1. The combined statement is assembled
from the lemmas of this file. -/
theorem zeroPointOscillatorEnergy_high_temperature
    (h ν k : ℝ) (hh : 0 < h) (hν : 0 < ν) (hk : 0 < k) :
    (∀ T : ℝ, 0 < T →
      zeroPointOscillatorEnergy h ν k T = h * ν / 2 *
        (Real.cosh (h * ν / (k * T) / 2) / Real.sinh (h * ν / (k * T) / 2))) ∧
    (∀ T : ℝ, 0 < T →
      planckOscillatorEnergy h ν k T < k * T ∧
        k * T < zeroPointOscillatorEnergy h ν k T) ∧
    ((fun T => planckOscillatorEnergy h ν k T -
        (k * T - h * ν / 2 + (h * ν) ^ 2 / (12 * k * T)))
      =O[atTop] (fun T : ℝ => (T ^ 3)⁻¹)) ∧
    ((fun T => zeroPointOscillatorEnergy h ν k T -
        (k * T + (h * ν) ^ 2 / (12 * k * T)))
      =O[atTop] (fun T : ℝ => (T ^ 3)⁻¹)) ∧
    Tendsto (fun T => zeroPointOscillatorEnergy h ν k T - k * T) atTop (𝓝 0) ∧
    Tendsto (fun T => planckOscillatorEnergy h ν k T - k * T)
      atTop (𝓝 (-(h * ν / 2))) ∧
    (∀ T : ℝ, 0 < T →
      DifferentiableAt ℝ (planckOscillatorEnergy h ν k) T ∧
      DifferentiableAt ℝ (zeroPointOscillatorEnergy h ν k) T ∧
      deriv (zeroPointOscillatorEnergy h ν k) T =
        deriv (planckOscillatorEnergy h ν k) T) :=
  ⟨fun _ hT => zeroPointOscillatorEnergy_eq_coth hh hν hk hT,
    fun _ hT => oscillatorEnergy_bracketing hh hν hk hT,
    planckOscillatorEnergy_expansion hh hν hk,
    zeroPointOscillatorEnergy_expansion hh hν hk,
    tendsto_zeroPointOscillatorEnergy_sub_classical hh hν hk,
    tendsto_planckOscillatorEnergy_sub_classical hh hν hk,
    fun _ hT => deriv_zeroPointOscillatorEnergy hh hν hk hT⟩

end Domains.Chemistry.Thermodynamics.QuantumOscillatorHighTemp
