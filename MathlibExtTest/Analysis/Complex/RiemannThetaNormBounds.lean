/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RiemannThetaNormBounds

open Complex Matrix
open scoped Real

variable {g : ℕ}

-- The point `e(0, 0)` is the origin.
example (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℕ) [NeZero r] : Siegel.torsionPoint τ r 0 0 = 0 := by
  ext i
  simp [Siegel.torsionPoint, mulVec, dotProduct]

-- For `g = 0`, David's constant is `1`.
example : Siegel.davidThetaConst 0 = 1 := by
  simp [Siegel.davidThetaConst]

-- David's constant is the constant of `Siegel.thetaNorm_sq_le_pow_mul_det_rpow`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) (z : Fin g → ℂ) :
    Siegel.thetaNorm τ z ^ 2 ≤ Siegel.davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) :=
  Siegel.thetaNorm_sq_le_pow_mul_det_rpow hτ z

-- Item 1 for `r = 2`, in existence form.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    ∃ a b : Fin g → Fin 2,
      (τ.map im).det ^ (1 / 2 : ℝ) ≤ Siegel.thetaNorm τ (Siegel.torsionPoint τ 2 a b) ^ 2 :=
  Siegel.exists_det_rpow_le_thetaNorm_sq_torsionPoint hτ even_two

-- Item 1 for `r = 4`, as a maximum.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    (τ.map im).det ^ (1 / 2 : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty fun p : (Fin g → Fin 4) × (Fin g → Fin 4) ↦
        Siegel.thetaNorm τ (Siegel.torsionPoint τ 4 p.1 p.2) ^ 2 :=
  Siegel.det_rpow_le_sup'_thetaNorm_sq hτ (by decide)

-- Every point of `(1/r)(ℤ^g + τℤ^g)` has the theta norm of some `e(a, b)`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (a b : Fin g → ℤ) :
    ∃ a' b' : Fin g → Fin 2,
      Siegel.thetaNorm τ ((1 / 2 : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ))) =
        Siegel.thetaNorm τ (Siegel.torsionPoint τ 2 a' b') := by
  simpa using Siegel.exists_thetaNorm_eq_thetaNorm_torsionPoint hτ (r := 2) a b

-- The two bounds for the sum, for `r = 2`: `(det Y)^{1/2} ≤ S ≤ 2^{2g} c_D(g) (det Y)^{1/2}`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) :
    (τ.map im).det ^ (1 / 2 : ℝ) ≤
        ∑ a : Fin g → Fin 2, ∑ b : Fin g → Fin 2,
          Siegel.thetaNorm τ (Siegel.torsionPoint τ 2 a b) ^ 2 ∧
      ∑ a : Fin g → Fin 2, ∑ b : Fin g → Fin 2,
          Siegel.thetaNorm τ (Siegel.torsionPoint τ 2 a b) ^ 2 ≤
        ((2 : ℕ) : ℝ) ^ (2 * g) * Siegel.davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) :=
  ⟨Siegel.det_rpow_le_sum_thetaNorm_sq hτ.1 even_two, Siegel.sum_thetaNorm_sq_le hτ 2⟩

-- The logarithmic lower bound alone, for `r = 2`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) :
    (g / 4 : ℝ) * Real.log 2 ≤
      1 / 2 * Real.log ((2 : ℝ) ^ ((g : ℝ) / 2) *
        ∑ a : Fin g → Fin 2, ∑ b : Fin g → Fin 2,
          Siegel.thetaNorm τ (Siegel.torsionPoint τ 2 a b) ^ 2) -
        1 / 4 * Real.log (τ.map im).det :=
  (Siegel.log_thetaNorm_sum_bounds hτ even_two).1

-- Item 2 of the whole statement, for `r = 2`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) (z : Fin g → ℂ) :
    Siegel.thetaNorm τ z ^ 2 ≤ Siegel.davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) :=
  (Siegel.pazuki_thetaNorm_bounds (g := g) even_two).2.1 τ hτ z

-- `c_D(g) > 0`, so `log c_D(g)` is a real bound.
example : 0 < Siegel.davidThetaConst g := Siegel.davidThetaConst_pos g
