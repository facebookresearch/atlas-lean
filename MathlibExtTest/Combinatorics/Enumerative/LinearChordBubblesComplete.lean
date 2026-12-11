/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LinearChordBubblesComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Test

/-- Positive nonzero test for `bubbleCount_formal_contour_integral`: at `n = 2, p = 1`,
the contour sum equals `bubbleCount 2 1 = 2`, and the odd `y`-exponent sum vanishes. -/
example :
    let s : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 0
    let w : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 1
    let y : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 2
    let G : MvPowerSeries (Fin 3) ℚ :=
      ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ * ((1 - w * s * y + w ^ 2 * y ^ 2)⁻¹ - 1)
    (∑ᶠ k : ℕ, ((2 * k).factorial / (2 ^ k * k.factorial) : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 (2 * k) + Finsupp.single 1 1 +
          Finsupp.single 2 4) G) = 2 ∧
    (∑ᶠ k : ℕ, ((2 * k).factorial / (2 ^ k * k.factorial) : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 (2 * k) + Finsupp.single 1 2 +
          Finsupp.single 2 3) G) = 0 := by
  have h := MetaMathlibExt.bubbleCount_formal_contour_integral
  refine ⟨?_, ?_⟩
  · simpa [MetaMathlibExt.bubbleCount_two_one] using h.1 2 1
  · simpa using h.2 1 2

/-- Positive nonzero test for `bubbleCount_formal_laplace_closed_form`: at `n = 2, p = 1`,
the formal Laplace sum equals `bubbleCount 2 1 = 2`. -/
example :
    let t : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 0
    let w : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 1
    let y : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 2
    let D : MvPowerSeries (Fin 3) ℚ := 1 - w * (1 - w * y)
    let integrand : MvPowerSeries (Fin 3) ℚ :=
      (1 - w) ^ 2 * (1 - w * y) ^ 2 * ((1 + w ^ 2 * y) * D ^ 2)⁻¹ *
          PowerSeries.subst ((2⁻¹ : ℚ) • (y * (t * w * (1 + w ^ 2 * y)⁻¹) ^ 2))
            (PowerSeries.exp ℚ) +
        ((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D ^ 2)⁻¹ * (w * y) +
            (1 - w * y) * D⁻¹ * (t ^ 2 * w * y ^ 3)) *
          PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * y)) (PowerSeries.exp ℚ)
    (∑ᶠ m : ℕ, (m.factorial : ℚ) *
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 1 + Finsupp.single 2 2)
        integrand) = 2 := by
  have h := MetaMathlibExt.bubbleCount_formal_laplace_closed_form 2 1 (by omega)
  simpa [MetaMathlibExt.bubbleCount_two_one] using h

/-- Positive test for `tendsto_bubbleCount_density` at `x = 1` along `p n = n - 1`,
and at the boundary `x = 2` along `p n = 2 * n - 2`. -/
example :
    Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) - 1) * MetaMathlibExt.bubbleCount n (n - 1) /
        ∑ q ∈ Finset.Icc 1 (2 * n - 2), (MetaMathlibExt.bubbleCount n q : ℝ))
      Filter.atTop
      (nhds (Real.exp 1 * (6 - 1) / (2 * (4 * Real.exp 1 - 2)) * Real.exp (-1 / 2))) := by
  apply MetaMathlibExt.tendsto_bubbleCount_density 1 (by norm_num) (by norm_num)
    (fun n => n - 1) (fun n => by omega)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hne : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_self hne]

example :
    Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) - 1) * MetaMathlibExt.bubbleCount n (2 * n - 2) /
        ∑ q ∈ Finset.Icc 1 (2 * n - 2), (MetaMathlibExt.bubbleCount n q : ℝ))
      Filter.atTop
      (nhds (Real.exp 1 * (6 - 2) / (2 * (4 * Real.exp 1 - 2)) * Real.exp (-2 / 2))) := by
  apply MetaMathlibExt.tendsto_bubbleCount_density 2 (by norm_num) le_rfl
    (fun n => 2 * n - 2) (fun _ => le_rfl)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hne : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [Nat.cast_sub (by omega : 2 ≤ 2 * n)]
  push_cast
  have : (2 * (n : ℝ) - 2) = 2 * ((n : ℝ) - 1) := by ring
  rw [this, mul_div_cancel_right₀ _ hne]

/-- Negative boundary test for `bubbleCount_formal_laplace_closed_form`: the hypothesis `1 ≤ n`
is necessary because at `n = 0, p = 0`, the constant term of `integrand` is `1` while
`bubbleCount 0 0 = 0`. -/
example :
    let t : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 0
    let w : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 1
    let y : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 2
    let D : MvPowerSeries (Fin 3) ℚ := 1 - w * (1 - w * y)
    let integrand : MvPowerSeries (Fin 3) ℚ :=
      (1 - w) ^ 2 * (1 - w * y) ^ 2 * ((1 + w ^ 2 * y) * D ^ 2)⁻¹ *
          PowerSeries.subst ((2⁻¹ : ℚ) • (y * (t * w * (1 + w ^ 2 * y)⁻¹) ^ 2))
            (PowerSeries.exp ℚ) +
        ((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D ^ 2)⁻¹ * (w * y) +
            (1 - w * y) * D⁻¹ * (t ^ 2 * w * y ^ 3)) *
          PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * y)) (PowerSeries.exp ℚ)
    MvPowerSeries.coeff 0 integrand ≠ (MetaMathlibExt.bubbleCount 0 0 : ℚ) := by
  intro t w y D integrand
  have hB00 : MetaMathlibExt.bubbleCount 0 0 = 0 := by decide
  rw [hB00, Nat.cast_zero, MvPowerSeries.coeff_zero_eq_constantCoeff]
  have hsub1 : PowerSeries.HasSubst ((2⁻¹ : ℚ) • (y * (t * w * (1 + w ^ 2 * y)⁻¹) ^ 2)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [t, w, y])
  have hc1 : MvPowerSeries.constantCoeff
      (PowerSeries.subst ((2⁻¹ : ℚ) • (y * (t * w * (1 + w ^ 2 * y)⁻¹) ^ 2))
        (PowerSeries.exp ℚ)) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst hsub1,
      finsum_eq_single _ 0]
    · simp [PowerSeries.coeff_exp]
    · intro d hd
      rw [smul_pow, map_smul, smul_eq_mul, smul_eq_mul]
      have h0 : MvPowerSeries.coeff 0 ((y * (t * w * (1 + w ^ 2 * y)⁻¹) ^ 2) ^ d) = 0 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_mul]
        simp [y, hd]
      rw [h0, mul_zero, mul_zero]
  have hc_int : MvPowerSeries.constantCoeff integrand = 1 := by
    dsimp only [integrand]
    have h1 : MvPowerSeries.constantCoeff ((1 + w ^ 2 * y) * D ^ 2)⁻¹ = 1 := by
      have hc : MvPowerSeries.constantCoeff ((1 + w ^ 2 * y) * D ^ 2) = 1 := by simp [D, w, y]
      have hmul := congrArg MvPowerSeries.constantCoeff
        (MvPowerSeries.inv_mul_cancel ((1 + w ^ 2 * y) * D ^ 2) (by rw [hc]; exact one_ne_zero))
      rw [map_mul, hc, mul_one, map_one] at hmul
      exact hmul
    have h2 : MvPowerSeries.constantCoeff
        ((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D ^ 2)⁻¹ * (w * y) +
          (1 - w * y) * D⁻¹ * (t ^ 2 * w * y ^ 3)) = 0 := by
      simp [t, w, y]
    simp only [map_add, map_mul, hc1, h1, h2, zero_mul, add_zero]
    simp [w, y]
  rw [hc_int]
  norm_num

end MetaMathlibExt.Test
