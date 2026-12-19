/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.ShearerStrainEnergy
import Mathlib.Tactic.NormNum

/-!
# Tests for Shearer's strain energy

In the reference configuration (`I₁ = 3`, `I₄ = 1`) the energy vanishes, and below the toe region
(`I₄ < 1`) only the matrix contributes.
-/

namespace DomainsTest.Biology.Physiology.ShearerStrainEnergy

open MathlibExt.Biology.Physiology.Shearer Real

example (φ μ E θ_o : ℝ) (hθ : cos θ_o ^ 2 ≤ 1) (hc : 0 < cos θ_o ^ 2) :
    shearerStrainEnergy φ μ E θ_o 3 1 = 0 := by
  have h1 : (1 : ℝ) ≤ (cos θ_o ^ 2)⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  simp [shearerStrainEnergy, h1]
  norm_num

example (φ μ E θ_o I₁ : ℝ) :
    shearerStrainEnergy φ μ E θ_o I₁ (1 / 2) = (1 - φ) * (μ / 2) * (I₁ - 3) := by
  simp [shearerStrainEnergy]
  norm_num

end DomainsTest.Biology.Physiology.ShearerStrainEnergy
