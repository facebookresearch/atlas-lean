/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ExactPlanarEquation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

open MathlibExt.Analysis.ODE
open MathlibExt.Probability.FokkerPlanck (pderiv)

namespace MathlibExtTest.Analysis.ODE.ExactPlanarEquation

/-!
# Tests for exact first-order equations in the plane

`0 dx + y dy = 0` is exact on the whole plane with the potential `y²/2`, which fixes coordinate
`0` as `x` and coordinate `1` as `y`. Lebl's Example 1.8.4,
`-y/(x²+y²) dx + x/(x²+y²) dy = 0`, is exact on the half-plane `x > 0` with the potential
`arctan (y/x)`, which is not differentiable on the `y`-axis away from the origin. The definition
requires differentiability and the partial-derivative equalities only in the half-plane.
-/

/-- `0 dx + y dy = 0` is exact on the whole plane, with potential `y²/2`. -/
example : IsExactPlanarEquation ⊤ (fun _ => 0) (fun z => (z : Fin 2 → ℝ) 1) := by
  refine ⟨fun z => z 1 * z 1 * (1 / 2), fun z => ?_⟩
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 (z : Fin 2 → ℝ)
  have h : HasFDerivAt (fun z : Fin 2 → ℝ => z 1 * z 1 * (1 / 2)) _ (z : Fin 2 → ℝ) :=
    (h1.fun_mul h1).mul_const (1 / 2 : ℝ)
  refine ⟨⟨_, h⟩, ?_, ?_⟩ <;> simp only [pderiv, h.fderiv] <;> simp
  ring

/-- Lebl, Example 1.8.4: `-y/(x²+y²) dx + x/(x²+y²) dy = 0` is exact on the half-plane
`x > 0`, with potential `arctan (y/x)`. -/
example :
    IsExactPlanarEquation ⟨{z | 0 < z 0}, isOpen_lt continuous_const (continuous_apply 0)⟩
      (fun z => -(z : Fin 2 → ℝ) 1 / ((z : Fin 2 → ℝ) 0 ^ 2 + (z : Fin 2 → ℝ) 1 ^ 2))
      (fun z => (z : Fin 2 → ℝ) 0 / ((z : Fin 2 → ℝ) 0 ^ 2 + (z : Fin 2 → ℝ) 1 ^ 2)) := by
  refine ⟨fun z => Real.arctan (z 1 * (z 0)⁻¹), fun z => ?_⟩
  have hx : (0 : ℝ) < (z : Fin 2 → ℝ) 0 := z.2
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 (z : Fin 2 → ℝ)
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 (z : Fin 2 → ℝ)
  have hinv := (hasDerivAt_inv hx.ne').comp_hasFDerivAt (z : Fin 2 → ℝ) h0
  have h : HasFDerivAt (fun z : Fin 2 → ℝ => Real.arctan (z 1 * (z 0)⁻¹)) _ (z : Fin 2 → ℝ) :=
    (Real.hasDerivAt_arctan _).comp_hasFDerivAt (z : Fin 2 → ℝ) (h1.fun_mul hinv)
  refine ⟨⟨_, h⟩, ?_, ?_⟩ <;> simp only [pderiv, h.fderiv] <;> simp <;> field_simp

end MathlibExtTest.Analysis.ODE.ExactPlanarEquation
