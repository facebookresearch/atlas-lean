/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.InhomogeneousMinimumInverse
public import MathlibExt.LinearAlgebra.Matrix.PosDef.MeanSquareDistance
public import MathlibExt.LinearAlgebra.Matrix.PosDef.PeriodizedGaussianMonotonicity

/-!
# Bound for the mean logarithm of the periodized Gaussian

Let `Y` be a real symmetric positive definite `g × g` matrix with `g ≥ 1`, `f_Y` the periodized
Gaussian (`Matrix.PosDef.periodizedGaussian`), `F = [0, 1]^g` with Lebesgue measure, and
`λ₁(Y⁻¹)` the first minimum of `ℤ^g` for the norm `‖x‖_{Y⁻¹} = √(ᵗx Y⁻¹ x)`, the square root of
`Matrix.PosDef.succMin` of `Y⁻¹` at the index `0`. This module proves
`Matrix.PosDef.integral_log_periodizedGaussian_two_le`: with `λ = min(λ₁(Y⁻¹), √(π/(3g)))`,
`∫_F log f_Y(2; x) dx ≤ -π/(6λ²) - g log λ - (g/2) log(6g/(πe))`.

For `t ∈ ]0, 2]`, the monotonicity of `t ↦ f_Y(t; x) exp(π t ψ_Y(x)²)` gives
`log f_Y(2; x) ≤ log f_Y(t; x) - π (2 - t) ψ_Y(x)²`. Integrating over `F`, and using
`∫_F log f_Y(t; ·) ≤ -(g/2) log t`
(`Matrix.PosDef.periodizedGaussian_antitoneOn_and_integral_log_le`),
`∫_F ψ_Y² ≥ μ(Y)²/3` (`Matrix.PosDef.inhomogeneousMinimum_sq_div_three_le_integral`) and
`2 μ(Y) λ₁(Y⁻¹) ≥ 1` (`Matrix.PosDef.one_le_two_mul_inhomogeneousMinimum_mul_sqrt_succMin_inv`),
gives `∫_F log f_Y(2; ·) ≤ -(g/2) log t - π (2 - t) / (12 λ₁(Y⁻¹)²)`. The choice
`t = 6gλ²/π ∈ ]0, 2]` gives the bound, in each of the cases `λ = λ₁(Y⁻¹)` and
`λ = √(π/(3g))`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2,
Proposition 2.4 and its proof, p. 4.
-/

public section

open Matrix MeasureTheory

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace PosDef

-- `log f_Y(2; x) ≤ log f_Y(t; x) - π (2 - t) ψ_Y(x)²` for `0 < t ≤ 2`.
private theorem log_periodizedGaussian_two_le (hY : Y.PosDef) {t : ℝ} (ht : 0 < t)
    (ht2 : t ≤ 2) (x : Fin g → ℝ) :
    Real.log (hY.periodizedGaussian 2 x) ≤
      Real.log (hY.periodizedGaussian t x) - Real.pi * (2 - t) * hY.intLatticeDist x ^ 2 := by
  have h := (hY.periodizedGaussian_antitoneOn_and_integral_log_le.1 x) ht
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) ht2
  have h2 := Real.log_le_log
    (mul_pos (hY.periodizedGaussian_pos two_pos x) (Real.exp_pos _)) h
  rw [Real.log_mul (hY.periodizedGaussian_pos two_pos x).ne' (Real.exp_pos _).ne',
    Real.log_mul (hY.periodizedGaussian_pos ht x).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h2
  linear_combination h2

-- `∫_F log f_Y(2; ·) ≤ -(g/2) log t - π (2 - t) / (12 λ₁(Y⁻¹)²)` for `0 < t ≤ 2`.
private theorem integral_log_periodizedGaussian_two_le_of_le_two (hY : Y.PosDef) (hg : 0 < g)
    {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian 2 x) ≤
      -(g : ℝ) / 2 * Real.log t - Real.pi * (2 - t) / (12 * hY.inv.succMin ⟨0, hg⟩) := by
  have hK : IsCompact (Set.Icc (0 : Fin g → ℝ) 1) := isCompact_Icc
  have hl2 : IntegrableOn (fun x => Real.log (hY.periodizedGaussian 2 x)) (Set.Icc 0 1) :=
    ((hY.continuousOn_periodizedGaussian two_pos).log fun x _ =>
      (hY.periodizedGaussian_pos two_pos x).ne').integrableOn_compact hK
  have hlt : IntegrableOn (fun x => Real.log (hY.periodizedGaussian t x)) (Set.Icc 0 1) :=
    ((hY.continuousOn_periodizedGaussian ht).log fun x _ =>
      (hY.periodizedGaussian_pos ht x).ne').integrableOn_compact hK
  have hpsi : IntegrableOn (fun x => hY.intLatticeDist x ^ 2) (Set.Icc 0 1) :=
    (hY.continuous_intLatticeDist.pow 2).continuousOn.integrableOn_compact hK
  have h1 : ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian 2 x) ≤
      (∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian t x)) -
        Real.pi * (2 - t) * ∫ x in Set.Icc (0 : Fin g → ℝ) 1, hY.intLatticeDist x ^ 2 := by
    rw [← integral_const_mul, ← integral_sub hlt (hpsi.const_mul _)]
    exact setIntegral_mono_on hl2 (hlt.sub (hpsi.const_mul _)) measurableSet_Icc
      fun x _ => log_periodizedGaussian_two_le hY ht ht2 x
  have hmean := hY.periodizedGaussian_antitoneOn_and_integral_log_le.2 t ht
  have hsq := hY.inhomogeneousMinimum_sq_div_three_le_integral
  have hlam := hY.one_le_two_mul_inhomogeneousMinimum_mul_sqrt_succMin_inv hg
  have hs := hY.inv.succMin_pos ⟨0, hg⟩
  have hss : √(hY.inv.succMin ⟨0, hg⟩) ^ 2 = hY.inv.succMin ⟨0, hg⟩ := Real.sq_sqrt hs.le
  have h3 : (1 : ℝ) * 1 ≤
      (2 * hY.inhomogeneousMinimum * √(hY.inv.succMin ⟨0, hg⟩)) *
        (2 * hY.inhomogeneousMinimum * √(hY.inv.succMin ⟨0, hg⟩)) :=
    mul_le_mul hlam hlam zero_le_one (by linarith)
  have h4 : 1 ≤ 4 * hY.inhomogeneousMinimum ^ 2 * hY.inv.succMin ⟨0, hg⟩ := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := h3
      _ = 4 * hY.inhomogeneousMinimum ^ 2 * √(hY.inv.succMin ⟨0, hg⟩) ^ 2 := by ring
      _ = _ := by rw [hss]
  have h5 : 1 / (12 * hY.inv.succMin ⟨0, hg⟩) ≤
      ∫ x in Set.Icc (0 : Fin g → ℝ) 1, hY.intLatticeDist x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc : 0 ≤ Real.pi * (2 - t) := mul_nonneg Real.pi_pos.le (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h5 hc
  rw [show Real.pi * (2 - t) * (1 / (12 * hY.inv.succMin ⟨0, hg⟩)) =
    Real.pi * (2 - t) / (12 * hY.inv.succMin ⟨0, hg⟩) by ring] at h6
  linarith

/-- **Bound for the mean logarithm of the periodized Gaussian.** Let `g ≥ 1`, `Y` a real
symmetric positive definite `g × g` matrix, `f_Y` its periodized Gaussian
(`Matrix.PosDef.periodizedGaussian`), and `F = [0, 1]^g` with Lebesgue measure. Let
`λ₁(Y⁻¹) = min_{m ∈ ℤ^g ∖ {0}} √(ᵗm Y⁻¹ m)` be the first minimum of `ℤ^g` for the norm of `Y⁻¹`,
the square root of `Matrix.PosDef.succMin` of `Y⁻¹` at the index `0`, and put
`λ = min(λ₁(Y⁻¹), √(π/(3g)))`. Then
`∫_F log f_Y(2; x) dx ≤ -π/(6λ²) - g log λ - (g/2) log(6g/(πe))`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2,
Proposition 2.4 and its proof, p. 4. -/
theorem integral_log_periodizedGaussian_two_le (hY : Y.PosDef) (hg : 0 < g) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian 2 x) ≤
      -Real.pi / (6 * (min √(hY.inv.succMin ⟨0, hg⟩) √(Real.pi / (3 * g))) ^ 2)
        - g * Real.log (min √(hY.inv.succMin ⟨0, hg⟩) √(Real.pi / (3 * g)))
        - g / 2 * Real.log (6 * g / (Real.pi * Real.exp 1)) := by
  set s := hY.inv.succMin ⟨0, hg⟩
  set lam := min √s √(Real.pi / (3 * g)) with hlam_def
  have hs : 0 < s := hY.inv.succMin_pos _
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hc : 0 < √(Real.pi / (3 * g)) := Real.sqrt_pos.mpr (by positivity)
  have hc2 : √(Real.pi / (3 * g)) ^ 2 = Real.pi / (3 * g) := Real.sq_sqrt (by positivity)
  have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hlam : 0 < lam := lt_min (Real.sqrt_pos.mpr hs) hc
  have hlamc : lam ≤ √(Real.pi / (3 * g)) := min_le_right _ _
  set t := 6 * g * lam ^ 2 / Real.pi with ht_def
  have ht : 0 < t := by positivity
  have ht2 : t ≤ 2 := by
    have hl2 : lam ^ 2 ≤ Real.pi / (3 * g) := hc2 ▸ pow_le_pow_left₀ hlam.le hlamc 2
    rw [ht_def, div_le_iff₀ Real.pi_pos]
    rw [le_div_iff₀ (by positivity)] at hl2
    nlinarith
  have hmain := integral_log_periodizedGaussian_two_le_of_le_two hY hg ht ht2
  -- `π (2 - t) / (12 λ₁(Y⁻¹)²) = π/(6λ²) - g/2` in both cases of the minimum.
  have hkey : Real.pi / (6 * lam ^ 2) - g / 2 ≤ Real.pi * (2 - t) / (12 * s) := by
    rcases min_choice √s √(Real.pi / (3 * g)) with h | h
    · rw [← hlam_def] at h
      rw [ht_def, h, hss]
      apply le_of_eq
      field_simp
      ring
    · rw [← hlam_def] at h
      rw [ht_def, h, hc2]
      have e1 : 6 * (g : ℝ) * (Real.pi / (3 * g)) / Real.pi = 2 := by
        field_simp
        ring
      have e2 : Real.pi / (6 * (Real.pi / (3 * g))) - g / 2 = 0 := by
        field_simp
        ring
      rw [e1, e2]
      simp
  have hlogt : Real.log t = Real.log (6 * g) + 2 * Real.log lam - Real.log Real.pi := by
    rw [ht_def, Real.log_div (by positivity) Real.pi_pos.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hloge : Real.log (6 * g / (Real.pi * Real.exp 1)) =
      Real.log (6 * g) - Real.log Real.pi - 1 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlogt] at hmain
  rw [hloge]
  linear_combination hmain + hkey

end PosDef

end Matrix
