/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.NegativeGREML.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Phenotypic repulsion and the size of the negative separation -/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.NegativeGREML

/-- Precision in a spectral direction after the quadratic repulsion tilt, with the
common noise-precision factor removed.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (6)–(7)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def tiltedPrecision (φ α t : ℝ) : ℝ := (1 + φ * t)⁻¹ + α * (t - 1)

/-- Denominator of the spectral repulsion variance in equation (7).

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (7)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
def repulsionDenom (φ α t : ℝ) : ℝ := 1 - α + α * (1 - φ) * t + α * φ * t ^ 2

/-- Variance of a rotated coordinate at noise precision one, in the repulsion model.
It represents a Gaussian variance only when the tilted precision is positive.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (6)–(7)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def repulsionVariance (φ α t : ℝ) : ℝ := (1 + φ * t) / repulsionDenom φ α t

/-- The reciprocal of the tilted precision is the rational variance in equation (7).

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (6)–(7)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The identity follows by combining the two precision terms over the untilted variance. -/
theorem repulsionVariance_eq_inv (φ α t : ℝ) (h : 1 + φ * t ≠ 0) :
    repulsionVariance φ α t = (tiltedPrecision φ α t)⁻¹ := by
  have hq : tiltedPrecision φ α t = repulsionDenom φ α t / (1 + φ * t) := by
    unfold tiltedPrecision repulsionDenom
    field_simp
    ring
  rw [hq, inv_div, repulsionVariance]

/-- In the super-repulsion regime `0 ≤ φ < α < 1`, every nonnegative spectral value
has positive denominator, including zero. One cannot replace `α < 1` with `α ≤ 1`
when a finite positive variance at zero is needed.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (7) and Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

Positivity is derived from the constant term and the two nonnegative higher-order terms. -/
theorem repulsionDenom_pos {φ α t : ℝ} (hφ : 0 ≤ φ) (hφα : φ < α)
    (hα : α < 1) (ht : 0 ≤ t) : 0 < repulsionDenom φ α t := by
  have ha : 0 ≤ α := hφ.trans hφα.le
  have hb : 0 ≤ 1 - φ := by linarith
  unfold repulsionDenom
  linarith [mul_nonneg (mul_nonneg ha hb) ht, mul_nonneg (mul_nonneg ha hφ) (sq_nonneg t)]

/-- A positive fixed spectrum may admit `α=1`, but at eigenvalue zero the denominator
then vanishes. Totalized real division there does not define a positive variance.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (7) and Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The endpoint calculation distinguishes pointwise normalizability from the C¹ hypothesis. -/
theorem repulsion_boundary_zero (φ : ℝ) : repulsionDenom φ 1 0 = 0 := by
  norm_num [repulsionDenom]

/-- The repulsion slope is the quotient-rule derivative, with squared denominator and
numerator `φ - α*(1+φ*t)^2`.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, derivative after equation (7)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The numerator is obtained by cancellation after applying the quotient rule. -/
theorem hasDerivAt_repulsionVariance (φ α t : ℝ) (h : repulsionDenom φ α t ≠ 0) :
    HasDerivAt (repulsionVariance φ α)
      ((φ - α * (1 + φ * t) ^ 2) / repulsionDenom φ α t ^ 2) t := by
  have hn : HasDerivAt (fun s => 1 + φ * s) φ t := by
    simpa using ((hasDerivAt_id t).const_mul φ).const_add 1
  have ht := hasDerivAt_id t
  have hd : HasDerivAt (repulsionDenom φ α) (α * (1 - φ) + 2 * α * φ * t) t := by
    have h₁ := ht.const_mul (α * (1 - φ))
    have h₂ := (ht.pow 2).const_mul (α * φ)
    convert ((h₁.const_add (1 - α)).add h₂) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  convert hn.div hd h using 1
  · rfl
  · rw [show φ * repulsionDenom φ α t - (1 + φ * t) * (α * (1 - φ) + 2 * α * φ * t) =
        φ - α * (1 + φ * t) ^ 2 by unfold repulsionDenom; ring]

/-- Above the repulsion threshold the spectral variance slope is strictly negative
on its positive domain, even though the original genetic variance ratio is nonnegative.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (7) and the following paragraph](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The sign follows from `1 ≤ 1+φ*t` on nonnegative spectral values. -/
theorem repulsion_deriv_neg {φ α t : ℝ} (hφ : 0 ≤ φ) (hφα : φ < α)
    (hα : α < 1) (ht : 0 ≤ t) : deriv (repulsionVariance φ α) t < 0 := by
  rw [(hasDerivAt_repulsionVariance φ α t (repulsionDenom_pos hφ hφα hα ht).ne').deriv]
  have hu : 1 ≤ 1 + φ * t := by linarith [mul_nonneg hφ ht]
  have hs : 1 ≤ (1 + φ * t) ^ 2 := by nlinarith
  have ha := hφ.trans hφα.le
  apply div_neg_of_neg_of_pos
  · have hmul := mul_le_mul_of_nonneg_left hs ha
    linarith
  · exact sq_pos_of_ne_zero (repulsionDenom_pos hφ hφα hα ht).ne'

/-- Negative separation in Proposition 1. The spectral maximum is an eigenvalue
`s_max²`, and `C₂,C₃` concern the averages of the *squares* of eigenvalues.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (12)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def separation (C₁ C₂ C₃ f₀ M : ℝ) : ℝ :=
  (1 / 6) / (C₃ * f₀ / (C₁ * C₂) + M - 1)

/-- The negative-separation constant is positive when the slope, spread, and numerator
are positive and the spectral maximum is at least one.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (12)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The conclusion follows from positivity before any division is performed. -/
theorem separation_pos {C₁ C₂ C₃ f₀ M : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (h₃ : 0 < C₃) (hf : 0 < f₀) (hM : 1 ≤ M) : 0 < separation C₁ C₂ C₃ f₀ M := by
  unfold separation
  have h := div_pos (mul_pos h₃ hf) (mul_pos h₁ h₂)
  exact div_pos (by norm_num) (by linarith)

/-- The Appendix A derivative estimate must be multiplied by the interval length.
The resulting bound is strictly smaller than the negative covariance margin `C₁*C₂`.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (12) and Appendix A after (A3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

Both normalized portions of the denominator in (12) are at most one. Thus the product
bound is at most `(108/125) * C₁ * C₂` rather than the printed derivative-only comparison. -/
theorem separation_times_bound {C₁ C₂ C₃ f₀ M : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (h₃ : 0 < C₃) (hf : 0 < f₀) (hM : 1 ≤ M) :
    let δ := separation C₁ C₂ C₃ f₀ M
    δ * (3 * C₃ * f₀) / (1 - δ * (M - 1)) ^ 3 < C₁ * C₂ := by
  let W := C₁ * C₂
  let A := C₃ * f₀ / W
  let B := M - 1
  let δ := separation C₁ C₂ C₃ f₀ M
  have hW : 0 < W := mul_pos h₁ h₂
  have hA : 0 < A := div_pos (mul_pos h₃ hf) hW
  have hB : 0 ≤ B := sub_nonneg.mpr hM
  have hAB : 0 < A + B := add_pos_of_pos_of_nonneg hA hB
  have he : δ = (1 / 6) / (A + B) := by
    unfold δ separation A B W
    congr 1
    ring
  have hmul (x : ℝ) (hx : x ≤ A + B) : δ * x ≤ 1 / 6 := by
    rw [he, div_mul_eq_mul_div]
    apply (div_le_iff₀ hAB).2
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have hWA : A * W = C₃ * f₀ := div_mul_cancel₀ _ hW.ne'
  have hnum : δ * (3 * C₃ * f₀) ≤ W / 2 := by
    have h := mul_le_mul_of_nonneg_right (hmul A (by linarith)) hW.le
    calc
      _ = δ * (3 * (C₃ * f₀)) := by ring
      _ = 3 * ((δ * A) * W) := by rw [← hWA]; ring
      _ ≤ W / 2 := by linarith
  have hb : δ * B ≤ 1 / 6 := hmul B (by linarith)
  have hD : (5 / 6 : ℝ) ^ 3 ≤ (1 - δ * B) ^ 3 := by
    gcongr
    linarith
  have hpos : 0 < (1 - δ * B) ^ 3 := lt_of_lt_of_le (by norm_num) hD
  change δ * (3 * C₃ * f₀) / (1 - δ * B) ^ 3 < W
  apply (div_lt_iff₀ hpos).2
  have h := mul_le_mul_of_nonneg_left hD hW.le
  nlinarith

end Domains.Biology.StatisticalGenetics.NegativeGREML
