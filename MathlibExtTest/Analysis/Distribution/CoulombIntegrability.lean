/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.CoulombIntegrability

/-!
# Checks for Schwartz–Coulomb integrability
-/

@[expose] public section

open MeasureTheory MathlibExt.Analysis.Distribution
open scoped SchwartzMap

namespace MathlibExtTest.Analysis.Distribution

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

-- Squaring one Schwartz function gives an integrable density even at its Coulomb centre.
example (f : 𝓢(ℝ³, ℝ)) (A : ℝ³) :
    Integrable (fun x ↦ f x ^ 2 / ‖x - A‖) := by
  simpa only [sq, div_eq_mul_inv] using schwartz_invNorm_integrable f f A

-- Two different squared densities may use the same coordinate space without separation.
example (f g : 𝓢(ℝ³, ℝ)) :
    Integrable (fun p : ℝ³ × ℝ³ ↦ (f p.1 ^ 2 * g p.2 ^ 2) / ‖p.1 - p.2‖) := by
  simpa only [sq, div_eq_mul_inv, mul_assoc] using schwartz_coulombKernel_integrable f f g g

example (r : ℝ³) : ‖r - r‖⁻¹ = 0 := by simp

-- Changing the kernel on the diagonal cannot change a product-space integral.
example : volume {p : ℝ³ × ℝ³ | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  simp

end MathlibExtTest.Analysis.Distribution
