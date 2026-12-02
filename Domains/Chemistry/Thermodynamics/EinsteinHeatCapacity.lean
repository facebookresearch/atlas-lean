/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Heat capacity of an Einstein solid

An Einstein solid has `3N` independent distinguishable quantum oscillators of one frequency.
Physically `N ≥ 1`, `ℏ, ω, k, T > 0`, and `ε₀ = 0` or `1` selects the energy levels
`(j + ε₀ / 2) ℏω` for natural `j`. Summing their Boltzmann weights gives the single-oscillator
partition function. Its logarithmic derivative yields the solid's mean energy; differentiating
in temperature shows that a constant zero-point shift does not change the heat capacity.
With `x = ℏω / (kT)`,
the hyperbolic-sine form gives strict bounds and monotonicity; the exponential form gives
the quadratic correction to the Dulong–Petit limit and the leading low-temperature equivalent.

The definitions use real division for all real arguments and every natural `N`. In particular,
the value of the defining quotient at `x = 0` is zero, not its limit from the physical domain.

## References

- P. Ellgen, *Thermodynamics and Chemical Equilibrium*, §22.6, “Energy and Heat Capacity of
  the ‘Einstein Crystal’” (mean energy and heat capacity).
- A. Einstein, “Die Plancksche Theorie der Strahlung und die Theorie der spezifischen Wärme”
  (1907), <https://doi.org/10.1002/andp.19063270110>.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.EinsteinHeatCapacity

open Filter Set Real Asymptotics
open scoped Topology

/-- Dimensionless heat capacity per oscillator, in units of `k`. The physical argument
`x = ℏω / (kT)` is positive; this quotient is defined on all reals, including zero. -/
noncomputable def einsteinFunction (x : ℝ) : ℝ :=
  x ^ 2 * exp x / (exp x - 1) ^ 2

/-- Mean energy of `3N` independent oscillators. Physically `N ≥ 1`, `ℏ, ω, k, T > 0`,
and `ε₀ ∈ {0, 1}` switches the zero-point energy off or on. The expression accepts any natural
`N` and arbitrary real parameters; outside the physical domain it denotes only the formula. -/
noncomputable def einsteinMeanEnergy (N : ℕ) (ℏ ω k ε₀ T : ℝ) : ℝ :=
  3 * (N : ℝ) * (ℏ * ω / (exp (ℏ * ω / (k * T)) - 1) + (ε₀ / 2) * ℏ * ω)

/-- Heat capacity of the solid for `N ≥ 1` and positive `ℏ, ω, k, T`, with or without the
zero-point shift. This formula extends to any natural `N` and all real arguments. -/
noncomputable def einsteinHeatCapacity (N : ℕ) (ℏ ω k T : ℝ) : ℝ :=
  3 * (N : ℝ) * k * einsteinFunction (ℏ * ω / (k * T))

/-- Single-oscillator partition sum over the levels `(j + ε₀/2) Δ`. Physically `Δ = ℏω > 0`,
`β = 1/(kT) > 0`, and `ε₀` is zero or one. The total sum is defined for all real parameters;
its convergence and closed form below are asserted only for positive `β, Δ`. -/
noncomputable def oscillatorPartition (Δ ε₀ β : ℝ) : ℝ :=
  ∑' j : ℕ, exp (-β * (((j : ℝ) + ε₀ / 2) * Δ))

/-- For positive level spacing `Δ` and inverse temperature `β`, the Boltzmann weights sum
to the geometric partition function. The shift `ε₀` may be any real, not just zero or one. -/
theorem hasSum_oscillatorWeights {Δ β : ℝ} (ε₀ : ℝ) (hΔ : 0 < Δ) (hβ : 0 < β) :
    HasSum (fun j : ℕ => exp (-β * (((j : ℝ) + ε₀ / 2) * Δ)))
      (exp (-(ε₀ / 2 * Δ) * β) / (1 - exp (-(β * Δ)))) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-(β * Δ))).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hΔ)))
  rw [div_eq_mul_inv]
  apply (h.mul_left (exp (-(ε₀ / 2 * Δ) * β))).congr_fun
  intro j
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  ring

private theorem log_partition_deriv {Δ β : ℝ} (ε₀ : ℝ) (hΔ : 0 < Δ) (hβ : 0 < β) :
    HasDerivAt (fun b => log (oscillatorPartition Δ ε₀ b))
      (-(Δ / (exp (β * Δ) - 1) + ε₀ / 2 * Δ)) β := by
  have hz {b : ℝ} (hb : 0 < b) : 1 - exp (-(b * Δ)) ≠ 0 :=
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb hΔ)))).ne'
  have hnum := (hasDerivAt_id β).const_mul (-(ε₀ / 2 * Δ))
  have hden := (((hasDerivAt_id β).mul_const Δ).neg.exp.const_sub 1).log (hz hβ)
  refine ((hnum.fun_sub hden).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hβ] with b hb
    rw [oscillatorPartition, (hasSum_oscillatorWeights ε₀ hΔ hb).tsum_eq,
      log_div (exp_ne_zero _) (hz hb), log_exp]
    rfl
  · dsimp
    rw [exp_neg]
    have he := (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hβ hΔ))).ne'
    field_simp
    ring

/-- At `ℏ, ω, k, T > 0`, the canonical negative logarithmic derivative of the partition sum
per oscillator, multiplied by `3N`, gives the stated mean energy. The physical `N ≥ 1` and
`ε₀ ∈ {0, 1}` are included; algebraically any natural `N` and real constant `ε₀` work. -/
theorem einsteinMeanEnergy_eq_neg_log_deriv (N : ℕ) {ℏ ω k T : ℝ} (ε₀ : ℝ)
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) (hT : 0 < T) :
    einsteinMeanEnergy N ℏ ω k ε₀ T =
      -(3 * (N : ℝ)) * deriv (fun β => log (oscillatorPartition (ℏ * ω) ε₀ β)) (1 / (k * T)) := by
  rw [(log_partition_deriv ε₀ (mul_pos hℏ hω) (one_div_pos.mpr (mul_pos hk hT))).deriv]
  simp only [einsteinMeanEnergy, one_div_mul_eq_div, neg_mul_neg, mul_assoc]

/-- For every nonzero real `x`, not only the physical `x > 0`, the Einstein function is the
square of the ratio of `x / 2` to its hyperbolic sine. -/
theorem einsteinFunction_eq_sinh {x : ℝ} (hx : x ≠ 0) :
    einsteinFunction x = ((x / 2) / sinh (x / 2)) ^ 2 := by
  have he : exp x - 1 ≠ 0 := sub_ne_zero.mpr (mt (exp_eq_one_iff x).mp hx)
  have h : exp x = exp (x / 2) * exp (x / 2) := by
    rw [← exp_add]
    congr 1
    ring
  have hs := sinh_ne_zero.mpr (div_ne_zero hx (by norm_num : (2 : ℝ) ≠ 0))
  rw [einsteinFunction, div_pow, div_eq_div_iff (pow_ne_zero 2 he) (pow_ne_zero 2 hs)]
  rw [sinh_eq, exp_neg, h]
  field_simp

/-- For positive `ℏ, ω, k, T`, differentiating the mean energy gives the heat capacity.
This holds for every natural `N` and every fixed real `ε₀`, not just the physical `N ≥ 1`
and the two physical choices `ε₀ = 0, 1`. -/
theorem hasDerivAt_einsteinMeanEnergy (N : ℕ) {ℏ ω k T : ℝ} (ε₀ : ℝ)
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (einsteinMeanEnergy N ℏ ω k ε₀) (einsteinHeatCapacity N ℏ ω k T) T := by
  have hc := hasDerivAt_const T (ℏ * ω)
  have hx := hc.fun_div ((hasDerivAt_id T).const_mul k) (mul_pos hk hT).ne'
  have he : 0 < exp (ℏ * ω / (k * T)) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  apply (((hc.fun_div (hx.exp.sub_const 1) he.ne').add_const (ε₀ / 2 * ℏ * ω)).const_mul
    (3 * (N : ℝ))).congr_deriv
  dsimp [einsteinHeatCapacity, einsteinFunction]
  field_simp
  ring

private theorem gap_pos {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ u > 0, 0 < deriv f u) {u : ℝ} (hu : 0 < u) : 0 < f u := by
  have h := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hf.continuousOn
    (by simpa only [interior_Ici, mem_Ioi] using hd)
  simpa only [h0] using h (le_refl 0 : 0 ∈ Ici (0 : ℝ)) hu.le hu

private theorem lt_sinh_pos {u : ℝ} (hu : 0 < u) : u < sinh u := by
  apply sub_pos.mp (gap_pos (f := fun t => sinh t - t) (by fun_prop) (by simp) ?_ hu)
  intro t ht
  have h : HasDerivAt (fun t => sinh t - t) (cosh t - 1) t :=
    (hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)
  rw [h.deriv]
  exact sub_pos.mpr (one_lt_cosh.mpr ht.ne')

private theorem sinh_lt_mul_cosh {u : ℝ} (hu : 0 < u) : sinh u < u * cosh u := by
  apply sub_pos.mp (gap_pos (f := fun t => t * cosh t - sinh t) (by fun_prop) (by simp) ?_ hu)
  intro t ht
  have h : HasDerivAt (fun t => t * cosh t - sinh t) (1 * cosh t + t * sinh t - cosh t) t :=
    ((hasDerivAt_id t).fun_mul (hasDerivAt_cosh t)).fun_sub (hasDerivAt_sinh t)
  simpa [h.deriv] using mul_pos ht (sinh_pos_iff.mpr ht)

private theorem ratio_strictAntiOn : StrictAntiOn (fun u : ℝ => u / sinh u) (Ioi 0) := by
  have hd (u : ℝ) (hu : 0 < u) := (hasDerivAt_id u).fun_div (hasDerivAt_sinh u)
    (sinh_pos_iff.mpr hu).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
  intro u hu
  rw [isOpen_Ioi.interior_eq] at hu
  rw [(hd u hu).deriv]
  exact div_neg_of_neg_of_pos (by simpa using sub_neg.mpr (sinh_lt_mul_cosh hu))
    (sq_pos_of_pos (sinh_pos_iff.mpr hu))

/-- For a positive (physical) argument `x`, the all-real Einstein function is strictly positive. -/
theorem einsteinFunction_pos {x : ℝ} (hx : 0 < x) : 0 < einsteinFunction x := by
  rw [einsteinFunction_eq_sinh hx.ne']
  exact sq_pos_of_pos (div_pos (half_pos hx) (sinh_pos_iff.mpr (half_pos hx)))

/-- At every `x > 0` the Einstein function is strictly less than its classical limit, one.
This bound concerns the physical half-line rather than the value assigned at zero. -/
theorem einsteinFunction_lt_one {x : ℝ} (hx : 0 < x) : einsteinFunction x < 1 := by
  have hu := half_pos hx
  have hs := sinh_pos_iff.mpr hu
  rw [einsteinFunction_eq_sinh hx.ne', sq_lt_one_iff_abs_lt_one, abs_of_pos (div_pos hu hs)]
  exact (div_lt_one hs).mpr (lt_sinh_pos hu)

/-- As the positive dimensionless frequency increases, the Einstein function strictly decreases.
No monotonicity on the entire real line is asserted. -/
theorem einsteinFunction_strictAntiOn : StrictAntiOn einsteinFunction (Ioi 0) := by
  intro x hx y hy hxy
  rw [einsteinFunction_eq_sinh (mem_Ioi.mp hy).ne', einsteinFunction_eq_sinh (mem_Ioi.mp hx).ne']
  apply pow_lt_pow_left₀ (ratio_strictAntiOn (half_pos hx) (half_pos hy) (by linarith))
    (div_pos (half_pos hy) (sinh_pos_iff.mpr (half_pos hy))).le (by decide)

/-- In the physical domain (`N ≥ 1` and `ℏ, ω, k, T > 0`), the heat capacity is positive and
strictly below `3Nk`. These strict inequalities are not claimed for the all-real extension. -/
theorem einsteinHeatCapacity_bounds {N : ℕ} (hN : 1 ≤ N) {ℏ ω k T : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) (hT : 0 < T) :
    0 < einsteinHeatCapacity N ℏ ω k T ∧ einsteinHeatCapacity N ℏ ω k T < 3 * (N : ℝ) * k := by
  have hscale : 0 < 3 * (N : ℝ) * k := by positivity
  have hx : 0 < ℏ * ω / (k * T) := by positivity
  exact ⟨mul_pos hscale (einsteinFunction_pos hx),
    (mul_lt_mul_of_pos_left (einsteinFunction_lt_one hx) hscale).trans_eq (mul_one _)⟩

/-- For `N ≥ 1` and positive `ℏ, ω, k`, the all-real capacity formula is strictly increasing
when restricted to physical temperatures `T > 0`. -/
theorem einsteinHeatCapacity_strictMonoOn {N : ℕ} (hN : 1 ≤ N) {ℏ ω k : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    StrictMonoOn (einsteinHeatCapacity N ℏ ω k) (Ioi 0) := by
  intro s hs t ht hst
  have hs' := mem_Ioi.mp hs
  have ht' := mem_Ioi.mp ht
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 3 * (N : ℝ) * k)
  exact einsteinFunction_strictAntiOn (div_pos (mul_pos hℏ hω) (mul_pos hk ht'))
    (div_pos (mul_pos hℏ hω) (mul_pos hk hs'))
    (div_lt_div_of_pos_left (mul_pos hℏ hω) (mul_pos hk hs') (mul_lt_mul_of_pos_left hst hk))

/-- As `x` tends to zero through positive values, the Einstein function tends to one.
This is a physical one-sided limit, not its value at zero under total real division. -/
theorem tendsto_einsteinFunction_zero_right : Tendsto einsteinFunction (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun u : ℝ => sinh u / u) (𝓝[>] 0) (𝓝 1) := by
    simpa [← inv_mul_eq_div, mul_comm, smul_eq_mul] using
      ((hasDerivAt_sinh 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0))
  have hh : Tendsto (fun z : ℝ => z / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Continuous.tendsto' (f := fun z : ℝ => z / 2) (by fun_prop) 0 0 (by norm_num)
        ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using
        div_pos (show 0 < x from hx) (by norm_num : (0 : ℝ) < 2)
  have hlim := ((hs.inv₀ one_ne_zero).pow 2).comp hh
  simp only [Function.comp_def, inv_div, inv_one, one_pow] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using
    (einsteinFunction_eq_sinh (mem_Ioi.mp hx).ne').symm

private theorem argument_hot {ℏ ω k : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (fun T => ℏ * ω / (k * T)) atTop (𝓝[>] 0) := by
  simp_rw [← div_div]
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop _, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using
    div_pos (div_pos (mul_pos hℏ hω) hk) hT

private theorem argument_cold {ℏ ω k : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (fun T => ℏ * ω / (k * T)) (𝓝[>] 0) atTop := by
  simp_rw [← div_div, div_eq_mul_inv (ℏ * ω / k)]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos (mul_pos hℏ hω) hk)

/-- For positive `ℏ, ω, k` the high-temperature limit is `3Nk` (Dulong–Petit).
The formula holds for any natural `N`, including zero in addition to the physical `N ≥ 1`. -/
theorem tendsto_einsteinHeatCapacity_atTop (N : ℕ) {ℏ ω k : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (einsteinHeatCapacity N ℏ ω k) atTop (𝓝 (3 * (N : ℝ) * k)) := by
  unfold einsteinHeatCapacity
  simpa only [Function.comp_def, mul_one] using
    ((tendsto_einsteinFunction_zero_right.comp (argument_hot hℏ hω hk)).const_mul (3 * (N : ℝ) * k))

-- The odd Taylor coefficients cancel in `exp x + exp (-x)`.
private theorem exp_pair_taylor :
    (fun x : ℝ => exp x + exp (-x) - 2 - x ^ 2 - x ^ 4 / 12) =O[𝓝 0] fun x => x ^ 6 := by
  have h := exp_sub_sum_range_isBigO_pow 6
  have hn := h.comp_tendsto
    (Continuous.tendsto' (f := fun x : ℝ => -x) (by fun_prop) 0 0 (by simp))
  have hn' : (fun x : ℝ => exp (-x) - ∑ i ∈ Finset.range 6, (-x) ^ i / (i.factorial : ℝ))
      =O[𝓝 0] (fun x => x ^ 6) := by
    simpa only [Function.comp_def, (by decide : Even 6).neg_pow] using hn
  refine (h.add hn').congr' (.of_forall fun x => ?_) Filter.EventuallyEq.rfl
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  ring

private theorem einsteinFunction_taylor :
    (fun x : ℝ => einsteinFunction x - (1 - x ^ 2 / 12)) =O[𝓝[>] 0] fun x => x ^ 4 := by
  -- `1 / E = 1 + x²/12 + r`, where division of the Taylor remainder by `x²` costs two orders.
  let r := fun x : ℝ => (exp x + exp (-x) - 2 - x ^ 2 - x ^ 4 / 12) / x ^ 2
  have hr : r =O[𝓝[>] 0] fun x => x ^ 4 := by
    have h := (exp_pair_taylor.mono nhdsWithin_le_nhds).mul
      (isBigO_refl (fun x : ℝ => (x ^ 2)⁻¹) (𝓝[>] 0))
    refine h.congr' (.of_forall fun x => (div_eq_mul_inv ..).symm) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' := (mem_Ioi.mp hx).ne'
    change x ^ 6 * (x ^ 2)⁻¹ = x ^ 4
    field_simp
  have hp : Tendsto (fun x : ℝ => 1 - x ^ 2 / 12) (𝓝[>] 0) (𝓝 1) :=
    (Continuous.tendsto' (by fun_prop) 0 1 (by norm_num)).mono_left nhdsWithin_le_nhds
  have hpr : (fun x => (1 - x ^ 2 / 12) * r x) =O[𝓝[>] 0] (fun x => x ^ 4) := by
    simpa using (hp.isBigO_one ℝ).mul hr
  have hc := isBigO_const_mul_self (1 / 144 : ℝ) (fun x : ℝ => x ^ 4) (𝓝[>] 0)
  have h := (tendsto_einsteinFunction_zero_right.isBigO_one ℝ).mul (hc.sub hpr)
  refine h.congr' ?_ (.of_forall fun _ => one_mul _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he := (sub_pos.mpr (one_lt_exp_iff.mpr (mem_Ioi.mp hx))).ne'
  have hx' := (mem_Ioi.mp hx).ne'
  dsimp [r, einsteinFunction]
  rw [exp_neg]
  field_simp
  ring

/-- For `ℏ, ω, k > 0`, the first correction to the Dulong–Petit value is
`-3Nk (θ/T)² / 12`, with remainder of order `1/T⁴`, where `θ = ℏω/k`. This high-temperature
expansion holds for physical `N ≥ 1` and also for the zero-oscillator extension. -/
theorem einsteinHeatCapacity_sub_quadratic_isBigO (N : ℕ) {ℏ ω k : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    (fun T => einsteinHeatCapacity N ℏ ω k T - 3 * (N : ℝ) * k * (1 - (ℏ * ω / k / T) ^ 2 / 12))
      =O[atTop] (fun T : ℝ => 1 / T ^ 4) := by
  have h := (einsteinFunction_taylor.comp_tendsto (argument_hot hℏ hω hk)).const_mul_left
    (3 * (N : ℝ) * k)
  apply IsBigO.of_const_mul_right (c := (ℏ * ω / k) ^ 4)
  refine h.congr (fun T => ?_) (fun T => ?_)
  · simp only [einsteinHeatCapacity, Function.comp_apply, div_div, mul_sub]
  · simp only [Function.comp_apply, ← div_div, div_pow, mul_one_div]

private theorem einsteinFunction_cold_form {x : ℝ} (hx : 0 < x) :
    einsteinFunction x = x ^ 2 * exp (-x) / (1 - exp (-x)) ^ 2 := by
  have he := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  have hn := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  rw [einsteinFunction, div_eq_div_iff (pow_ne_zero 2 he) (pow_ne_zero 2 hn), exp_neg]
  field_simp

private theorem cold_factor : Tendsto (fun x : ℝ => ((1 - exp (-x)) ^ 2)⁻¹) atTop (𝓝 1) := by
  simpa only [sub_zero, one_pow, inv_one] using
    (((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).pow 2).inv₀ (by norm_num))

/-- For physical `N ≥ 1` and positive `ℏ, ω, k`, the ratio of the capacity to `3Nk x² exp(-x)`
tends to one as `T → 0⁺`, where `x = ℏω/(kT)`. The normalization excludes the zero solid and
makes no claim at the value `T = 0` of the all-real extension. -/
theorem tendsto_einsteinHeatCapacity_div_leading {N : ℕ} (hN : 1 ≤ N) {ℏ ω k : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (fun T => let x := ℏ * ω / (k * T)
      einsteinHeatCapacity N ℏ ω k T / (3 * (N : ℝ) * k * x ^ 2 * exp (-x))) (𝓝[>] 0) (𝓝 1) := by
  apply (cold_factor.comp (argument_cold hℏ hω hk)).congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' := mem_Ioi.mp hT
  have hx := div_pos (mul_pos hℏ hω) (mul_pos hk hT')
  have hscale : 0 < 3 * (N : ℝ) * k := by positivity
  dsimp only [Function.comp_apply, einsteinHeatCapacity]
  rw [einsteinFunction_cold_form hx]
  field_simp

/-- With `ℏ, ω, k > 0`, the heat capacity divided by any natural power of `T` tends to zero
as `T → 0⁺`. The physical case is `N ≥ 1`; the result also holds for the empty solid,
and does not evaluate the all-real formula at `T = 0`. -/
theorem tendsto_einsteinHeatCapacity_div_pow (N m : ℕ) {ℏ ω k : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (fun T => einsteinHeatCapacity N ℏ ω k T / T ^ m) (𝓝[>] 0) (𝓝 0) := by
  have h := (((tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 2)).mul cold_factor).comp
    (argument_cold hℏ hω hk)).const_mul (3 * (N : ℝ) * k / (ℏ * ω / k) ^ m)
  simp only [mul_one, mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' := mem_Ioi.mp hT
  rw [einsteinHeatCapacity, einsteinFunction_cold_form (div_pos (mul_pos hℏ hω) (mul_pos hk hT'))]
  simp only [Function.comp_apply, pow_add, ← div_div, div_pow (ℏ * ω / k) T m]
  field_simp

/-- For every real exponent `p` and positive `ℏ, ω, k`, division by `T ^ p` still leaves a
zero limit as `T → 0⁺`. This includes every physical `N ≥ 1` and the empty solid `N = 0`;
only positive temperatures enter the estimate, not the all-real value at zero. -/
theorem tendsto_einsteinHeatCapacity_div_rpow (N : ℕ) (p : ℝ) {ℏ ω k : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (fun T => einsteinHeatCapacity N ℏ ω k T / T ^ p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge p
  have hc {T : ℝ} (hT : 0 < T) : 0 ≤ einsteinHeatCapacity N ℏ ω k T :=
    mul_nonneg (by positivity) (einsteinFunction_pos (div_pos (mul_pos hℏ hω) (mul_pos hk hT))).le
  apply squeeze_zero' _ _ (tendsto_einsteinHeatCapacity_div_pow N m hℏ hω hk)
  · filter_upwards [self_mem_nhdsWithin] with T hT using
      div_nonneg (hc hT) (rpow_pos_of_pos (mem_Ioi.mp hT) p).le
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with T hT h1
    have ht := mem_Ioi.mp hT
    apply div_le_div_of_nonneg_left (hc ht) (pow_pos ht m)
    simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_ge ht (mem_Iio.mp h1).le hm

end Domains.Chemistry.Thermodynamics.EinsteinHeatCapacity
