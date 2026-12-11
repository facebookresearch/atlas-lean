/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/E2.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.Quasimodular`; adapted the proofs to the current Mathlib API; used Mathlib's
`EisensteinSeries.E2` in place of local aliases and derived the `q`-expansions of `E2` from
Mathlib's.
-/

module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators

/-!
# The Eisenstein series `E₂`

For Mathlib's weight-2 Eisenstein series `EisensteinSeries.E2`, this file proves periodicity in
the form `E2 (1 +ᵥ z) = E2 z`, the explicit `S`-transformation
`E2 (S • z) = z ^ 2 * (E2 z + 6 / (π i z))` and the Lambert series expansion
`E2 z = 1 - 24 ∑ n qⁿ / (1 - qⁿ)`.

## Main statements
* `E₂_periodic`, `E₂_transform`, `E₂_S_transform`
* `E₂_eq`, `E₂_eq_sigma_qexp`, `E₂_eq_qexp`
-/

namespace MathlibExt.Quasimodular

open MathlibExt.SlashGenerators

@[expose] public section

open EisensteinSeries ModularForm UpperHalfPlane TopologicalSpace Set MeasureTheory intervalIntegral
  Metric Filter Function Complex MatrixGroups
open ArithmeticFunction

open scoped Interval Real NNReal ENNReal Topology BigOperators Nat
open scoped ArithmeticFunction.sigma

noncomputable section

/-- E₂ is 1-periodic: E₂(z + 1) = E₂(z). -/
lemma E₂_periodic (z : ℍ) : E2 ((1 : ℝ) +ᵥ z) = E2 z := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.T) z
  rw [modular_slash_T_apply] at h
  simpa [EisensteinSeries.D2_T] using h

/-- The weight-2 slash action of `S` sends `E₂` to `E₂ + 6 / (π i z)`. -/
lemma E₂_transform (z : ℍ) : (E2 ∣[(2 : ℤ)] ModularGroup.S) z =
    E2 z + 6 / (π * Complex.I * z) := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) z
  have h' : (E2 ∣[(2 : ℤ)] ModularGroup.S) z =
      E2 z - (1 / (2 * riemannZeta 2)) * (2 * π * Complex.I / z) := by
    simpa [EisensteinSeries.D2_S, smul_eq_mul] using h
  rw [riemannZeta_two] at h'
  have hpi : (π : ℂ) ≠ 0 := by simp
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  calc
    (E2 ∣[(2 : ℤ)] ModularGroup.S) z =
        E2 z - 1 / (2 * (π ^ 2 / (6 : ℂ))) * (2 * π * Complex.I / z) := h'
    _ = E2 z + 6 / (π * Complex.I * z) := by
      field_simp [hpi, hI, hz]
      ring_nf
      simp [Complex.I_sq, add_comm]

/-- E₂ transforms under S as: E₂(-1/z) = z² · (E₂(z) + 6/(πIz)). -/
lemma E₂_S_transform (z : ℍ) :
    E2 (ModularGroup.S • z) = z ^ 2 * (E2 z + 6 / (π * Complex.I * z)) := by
  have h := E₂_transform z
  rw [SL_slash_apply, ModularGroup.denom_S, zpow_neg, zpow_two] at h
  have hz2 : (z : ℂ) * (z : ℂ) ≠ 0 := mul_ne_zero (ne_zero z) (ne_zero z)
  rw [sq, mul_comm]
  -- `only` is required here; without it simp rewrites the congrArg term structure
  simpa only [mul_assoc, inv_mul_cancel₀ hz2, mul_one] using congrArg (· * ((z : ℂ) * (z : ℂ))) h

/-- The Lambert series expansion `E₂(z) = 1 - 24 ∑_{n ≥ 1} n qⁿ / (1 - qⁿ)` with `q = exp(2πiz)`. -/
lemma E₂_eq (z : UpperHalfPlane) : E2 z =
    1 - 24 * ∑' n : ℕ+, ↑n * cexp (2 * π * Complex.I * n * z) /
                        (1 - cexp (2 * π * Complex.I * n * z)) := by
  rw [EisensteinSeries.E2]
  simp only [Pi.smul_apply, smul_eq_mul, one_div]
  rw [EisensteinSeries.G2_eq_tsum_cexp]
  rw [mul_sub]
  congr 1
  · rw [riemannZeta_two]; field_simp
  · rw [← mul_assoc]
    congr 1
    · rw [riemannZeta_two]
      have hpi : (π : ℂ) ≠ 0 := by simp
      grind
    · calc
        ∑' n : ℕ+, sigma 1 n * cexp (2 * π * Complex.I * z) ^ (n : ℕ)
            = ∑' n : ℕ+, (n : ℂ) ^ 1 * cexp (2 * π * Complex.I * z) ^ (n : ℕ) /
                (1 - cexp (2 * π * Complex.I * z) ^ (n : ℕ)) := by
                  simpa [pow_one] using
                    (tsum_pow_div_one_sub_eq_tsum_sigma
                      (r := cexp (2 * π * Complex.I * z))
                        (UpperHalfPlane.norm_exp_two_pi_I_lt_one z) 1).symm
        _ = ∑' n : ℕ+, ↑n * cexp (2 * π * Complex.I * n * z) /
            (1 - cexp (2 * π * Complex.I * n * z)) :=
          tsum_congr fun n => by
            rw [show cexp (2 * π * Complex.I * n * z) =
                cexp (2 * π * Complex.I * z) ^ (n : ℕ) from by
              rw [← Complex.exp_nat_mul]; congr 1; ring]
            simp [pow_one]

/-- The `q`-expansion `E2 z = 1 - 24 ∑_{n ≥ 1} σ₁(n) exp (2πinz)`: Mathlib's
`EisensteinSeries.E2_eq_tsum_cexp`, with `exp (2πiz) ^ n` written as `exp (2πinz)`. -/
lemma E₂_eq_sigma_qexp (z : ℍ) :
    E2 z = 1 - 24 * ∑' n : ℕ+, (σ 1 n : ℂ) * cexp (2 * π * Complex.I * (n : ℂ) * (z : ℂ)) := by
  have h (n : ℕ+) : cexp (2 * π * Complex.I * z) ^ (n : ℕ) =
      cexp (2 * π * Complex.I * (n : ℂ) * z) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  simp only [E2_eq_tsum_cexp, h]

/-- The `ℕ`-indexed `q`-expansion of `E2` (including the constant term):
`E2 z = ∑ₙ aₙ exp (2πinz)` with `a₀ = 1` and `aₙ = -24 σ₁(n)` for `n ≥ 1`. This is Mathlib's
`EisensteinSeries.hasSum_qExpansion_E2`, with `exp (2πiz) ^ n` written as `exp (2πinz)`. -/
lemma E₂_eq_qexp (z : ℍ) :
    E2 z = ∑' n : ℕ, (if n = 0 then (1 : ℂ) else (-24 : ℂ) * (σ 1 n : ℂ)) *
      cexp (2 * π * Complex.I * (n : ℂ) * (z : ℂ)) := by
  refine (hasSum_qExpansion_E2 z).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [smul_eq_mul, ← Complex.exp_nat_mul]
  ring_nf

end
end
end MathlibExt.Quasimodular
