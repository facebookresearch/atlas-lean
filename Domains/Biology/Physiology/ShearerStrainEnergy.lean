/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shearer strain energy for ligaments and tendons

Shearer's strain energy for an incompressible ligament or tendon with crimped collagen fibrils,
in terms of the strain invariants `I₁` and `I₄` (`shearerStrainEnergy`).

Source: T. Shearer, "A new strain energy function for the hyperelastic modelling of ligaments and
tendons based on fascicle microstructure", Journal of Biomechanics 48 (2015), 290–297,
https://doi.org/10.1016/j.jbiomech.2014.11.031, Section 3, equations (38)–(55).
-/

@[expose] public section

namespace MathlibExt.Biology.Physiology.Shearer

open Real

/-- Shearer's strain energy for an incompressible ligament or tendon whose fascicles contain
crimped collagen fibrils, with outer crimp angle `θ_o` (`0 < θ_o < π/2` in the model), fascicle
volume fraction `φ`, matrix shear modulus `μ` and fibril Young's modulus `E`, as a function of the
strain invariants `I₁` and `I₄`:
`W(I₁, I₄) = (1 - φ) (μ / 2) (I₁ - 3) + φ W_f(I₄)`, where the fibre energy is
`W_f(I₄) = 0` for `I₄ < 1`,
`W_f(I₄) = E / (6 sin² θ_o) (4 √I₄ - 3 log I₄ - 1 / I₄ - 3)` for `1 ≤ I₄ ≤ 1 / cos² θ_o`, and
`W_f(I₄) = E (β √I₄ - (1/2) log I₄ + η)` for `I₄ > 1 / cos² θ_o`, with
`β = 2 (1 - cos³ θ_o) / (3 sin² θ_o)` and
`η = -1/2 - (cos² θ_o / sin² θ_o) log (1 / cos θ_o)`.

Source: T. Shearer, "A new strain energy function for the hyperelastic modelling of ligaments and
tendons based on fascicle microstructure", Journal of Biomechanics 48 (2015), 290–297,
https://doi.org/10.1016/j.jbiomech.2014.11.031, Section 3, equations (38)–(55), including the
integration constants (51) and the matrix energy (52). -/
noncomputable def shearerStrainEnergy (φ μ E θ_o I₁ I₄ : ℝ) : ℝ :=
  let β := 2 * (1 - cos θ_o ^ 3) / (3 * sin θ_o ^ 2)
  let η := -1 / 2 - cos θ_o ^ 2 / sin θ_o ^ 2 * log (1 / cos θ_o)
  let W_f : ℝ :=
    if I₄ < 1 then 0
    else if I₄ ≤ 1 / cos θ_o ^ 2 then
      E / (6 * sin θ_o ^ 2) * (4 * √I₄ - 3 * log I₄ - 1 / I₄ - 3)
    else E * (β * √I₄ - 1 / 2 * log I₄ + η)
  (1 - φ) * (μ / 2) * (I₁ - 3) + φ * W_f

end MathlibExt.Biology.Physiology.Shearer
