/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ThetaNormJensen

open Complex Matrix MeasureTheory
open scoped Real

variable {g : ℕ}

-- On Siegel's fundamental domain, at `y = 0`: the `[-∞, +∞)` integral of `log ‖s‖²` over the
-- real cube `[0, 1]^g` is at most `log f_Y(2; 0)`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) :
    ((∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1,
        (ENNReal.log (ENNReal.ofReal
          (Siegel.thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ (0 : Fin g → ℝ))) ^ 2))).toENNReal :
          ENNReal) : EReal) -
      ((∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1,
        (-ENNReal.log (ENNReal.ofReal
          (Siegel.thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ (0 : Fin g → ℝ))) ^ 2))).toENNReal :
          ENNReal) : EReal) ≤
      (Real.log (√((τ.map im).det) * ∑' m : Fin g → ℤ,
        Real.exp (-π * 2 * (((0 : Fin g → ℝ) - Int.cast ∘ m) ⬝ᵥ (τ.map im) *ᵥ
          ((0 : Fin g → ℝ) - Int.cast ∘ m)))) : EReal) :=
  (Siegel.integral_log_thetaNorm_sq_add_mulVec_le hτ.1 0).2.2

-- The positive part of the integral is finite, so the integral is defined in `[-∞, +∞)`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (y : Fin g → ℝ) :
    ∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1,
        (ENNReal.log (ENNReal.ofReal
          (Siegel.thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2))).toENNReal < ⊤ :=
  (Siegel.integral_log_thetaNorm_sq_add_mulVec_le hτ y).2.1

-- The integrand is bounded above.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (y : Fin g → ℝ) :
    ∃ C : ℝ, ∀ x : Fin g → ℝ,
      ENNReal.log (ENNReal.ofReal (Siegel.thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2)) ≤
        C :=
  (Siegel.integral_log_thetaNorm_sq_add_mulVec_le hτ y).1

-- At a zero of `θ`, the integrand is `-∞`; elsewhere it is the real logarithm.
example (t : ℝ) : ENNReal.log (ENNReal.ofReal (0 * t)) = ⊥ := by
  simp

example (t : ℝ) (ht : 0 < t) : ENNReal.log (ENNReal.ofReal t) = (Real.log t : EReal) :=
  ENNReal.log_ofReal_of_pos ht

#print axioms Siegel.integral_log_thetaNorm_sq_add_mulVec_le
