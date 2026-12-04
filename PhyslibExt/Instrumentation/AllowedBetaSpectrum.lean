/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The allowed beta spectrum shape

## i. Overview

The unnormalized spectrum with constant shape factor and Coulomb correction set to `1`
is the starting point. See Paola Cappellaro, *Introduction to Applied Nuclear Physics*,
§7.2, for the energy-spectrum formula and Fermi–Kurie relation. This module concerns
only the mathematical consequences of the model in electron rest-energy units.

## ii. Key result

`WantedExt.Physics.allowedBetaSpectrum_shape` proves the support, normalization,
one-sided endpoint limits, and Kurie identity. The namespace is retained for compatibility.
-/

open MeasureTheory Filter Topology Set

namespace WantedExt.Physics

open Real

/-- Work in units with `m_e * c ^ 2 = 1` for energies and `m_e * c = 1` for momenta, and let
`W₀ > 1`. For `W ≥ 1` let `p W = √(W ^ 2 - 1)`, and define the allowed beta spectrum shape
`ρ W = p W * W * (W₀ - W) ^ 2` for `1 ≤ W ≤ W₀` and `ρ W = 0` otherwise; with kinetic energy
`T = W - 1` and endpoint `Q = W₀ - 1` this is the allowed spectrum
`N T ∝ p * E * (Q - T) ^ 2` with a
constant shape factor and the Coulomb correction factor set to `1`. Then:

1. `ρ` is continuous and nonnegative, and positive exactly on `(1, W₀)`; hence `ρ` is integrable
   with `Z = ∫ W, ρ W` satisfying `0 < Z`, and `ρ / Z` is a probability density: it is nonnegative
   with integral `1`;
2. `ρ W / (W₀ - W) ^ 2 → p W₀ * W₀` as `W → W₀⁻`;
3. `ρ W / √(W - 1) → √2 * (W₀ - 1) ^ 2` as `W → 1⁺`;
4. on `(1, W₀)` the Kurie function `√(ρ W / (p W * W))` equals `W₀ - W`.

The density is a mathematical model only: the Coulomb factor, forbidden shapes and every measured
value lie outside it.

Sources: "Beta decay", Wikipedia (revision 1387075637), sections "Beta emission spectrum" and
"Kurie plot". The originals, E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Zeitschrift für
Physik 88 (1934), 161–177, and F. N. D. Kurie, J. R. Richardson and H. C. Paxton, Physical Review 49
(1936), 368–381, are cited for attribution only and were not consulted. -/
public theorem allowedBetaSpectrum_shape {W₀ : ℝ} (hW₀ : 1 < W₀) :
    let ρ : ℝ → ℝ := fun W => if 1 ≤ W ∧ W ≤ W₀ then √(W ^ 2 - 1) * W * (W₀ - W) ^ 2 else 0
    (Continuous ρ ∧ (∀ W, 0 ≤ ρ W) ∧ (∀ W, 0 < ρ W ↔ W ∈ Ioo 1 W₀) ∧ Integrable ρ ∧
      0 < ∫ W, ρ W ∧ (∀ W, 0 ≤ ρ W / ∫ W', ρ W') ∧ ∫ W, ρ W / (∫ W', ρ W') = 1) ∧
    Tendsto (fun W => ρ W / (W₀ - W) ^ 2) (𝓝[<] W₀) (𝓝 (√(W₀ ^ 2 - 1) * W₀)) ∧
    Tendsto (fun W => ρ W / √(W - 1)) (𝓝[>] 1) (𝓝 (√2 * (W₀ - 1) ^ 2)) ∧
    ∀ W ∈ Ioo 1 W₀, √(ρ W / (√(W ^ 2 - 1) * W)) = W₀ - W := by
  intro ρ
  have hfactor (W : ℝ) : W ^ 2 - 1 = (W - 1) * (W + 1) := by ring
  -- The positive part of W is needed even below -1, where the square root is nonzero.
  have hformula (W : ℝ) :
      ρ W = √(W ^ 2 - 1) * max W 0 * (max (W₀ - W) 0) ^ 2 := by
    change (if 1 ≤ W ∧ W ≤ W₀ then _ else _) = _
    by_cases hlo : 1 ≤ W
    · by_cases hhi : W ≤ W₀
      · rw [ite_eq_left ⟨hlo, hhi⟩, max_eq_left (zero_le_one.trans hlo),
          max_eq_left (sub_nonneg.mpr hhi)]
      · simp [hlo, hhi, max_eq_right (sub_nonpos.mpr (le_of_not_ge hhi))]
    · by_cases hnonpos : W ≤ 0
      · simp [hlo, max_eq_right hnonpos]
      · have hs : W ^ 2 - 1 ≤ 0 := by
          rw [hfactor]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hlo))
            (add_nonneg (le_of_not_ge hnonpos) zero_le_one)
        simp [hlo, sqrt_eq_zero_of_nonpos hs]
  have hcont : Continuous ρ := by
    simp only [show ρ = (fun W ↦ √(W ^ 2 - 1) * max W 0 * (max (W₀ - W) 0) ^ 2) from
      funext hformula]
    fun_prop
  have hnonneg (W : ℝ) : 0 ≤ ρ W := by
    rw [hformula]
    exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (le_max_right _ _)) (sq_nonneg _)
  have hinside (W : ℝ) (hW : W ∈ Ioo 1 W₀) :
      ρ W = √(W ^ 2 - 1) * W * (W₀ - W) ^ 2 :=
    ite_eq_left ⟨hW.1.le, hW.2.le⟩
  have hp (W : ℝ) (hW : W ∈ Ioo 1 W₀) : 0 < √(W ^ 2 - 1) * W := by
    have hWpos : 0 < W := zero_lt_one.trans hW.1
    rw [hfactor]
    exact mul_pos (sqrt_pos.2 (mul_pos (sub_pos.mpr hW.1) (add_pos hWpos zero_lt_one))) hWpos
  have hzero (W : ℝ) (hout : W ∉ Ioo 1 W₀) : ρ W = 0 := by
    by_cases hW : 1 ≤ W ∧ W ≤ W₀
    · by_cases hlo : 1 < W
      · have heq : W = W₀ := hW.2.antisymm (le_of_not_gt fun hlt ↦ hout ⟨hlo, hlt⟩)
        simp [ρ, heq]
      · have heq : W = 1 := (le_of_not_gt hlo).antisymm hW.1
        simp [ρ, heq]
    · exact ite_eq_right hW
  have hpos (W : ℝ) : 0 < ρ W ↔ W ∈ Ioo 1 W₀ := by
    constructor
    · intro h
      by_contra hout
      exact h.ne' (hzero W hout)
    · intro hW
      rw [hinside W hW]
      exact mul_pos (hp W hW) (sq_pos_of_pos (sub_pos.mpr hW.2))
  have hcompact : HasCompactSupport ρ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (1 : ℝ)) (b := W₀)) ?_
    intro W hW
    have hinterior : W ∈ Ioo 1 W₀ := by
      by_contra hout
      exact hW (hzero W hout)
    exact Ioo_subset_Icc_self hinterior
  have hmid : (1 + W₀) / 2 ∈ Ioo (1 : ℝ) W₀ := ⟨by linarith, by linarith⟩
  have hZ : 0 < ∫ W, ρ W :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcompact hnonneg
      ((hpos _).2 hmid).ne'
  refine ⟨⟨hcont, hnonneg, hpos, hcont.integrable_of_hasCompactSupport hcompact, hZ,
    fun W ↦ div_nonneg (hnonneg W) hZ.le, ?_⟩, ?_, ?_, ?_⟩
  · rw [integral_div, div_self hZ.ne']
  · have h : Continuous (fun W : ℝ ↦ √(W ^ 2 - 1) * W) := by fun_prop
    have ht : Tendsto (fun W : ℝ ↦ √(W ^ 2 - 1) * W) (𝓝[<] W₀)
        (𝓝 (√(W₀ ^ 2 - 1) * W₀)) := h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hW₀] with W hW
    rw [hinside W hW, mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_pos.mpr hW.2).ne')]
  · have h : Continuous (fun W : ℝ ↦ √(W + 1) * W * (W₀ - W) ^ 2) := by fun_prop
    have ht : Tendsto (fun W : ℝ ↦ √(W + 1) * W * (W₀ - W) ^ 2) (𝓝[>] 1)
        (𝓝 (√2 * (W₀ - 1) ^ 2)) := by
      simpa only [one_add_one_eq_two, mul_one] using
        (h.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hW₀] with W hW
    rw [hinside W hW, hfactor W, sqrt_mul (sub_nonneg.mpr hW.1.le)]
    simp only [mul_assoc, mul_div_cancel_left₀ _ (sqrt_pos.2 (sub_pos.mpr hW.1)).ne']
  · intro W hW
    rw [hinside W hW, mul_div_cancel_left₀ _ (hp W hW).ne', sqrt_sq (sub_nonneg.mpr hW.2.le)]

end WantedExt.Physics
