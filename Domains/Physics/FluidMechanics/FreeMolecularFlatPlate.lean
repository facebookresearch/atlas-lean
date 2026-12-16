/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Free-molecular flat-plate drag and lift coefficients

The drag and lift coefficients of a flat plate in a collisionless Maxwellian stream, as functions
of the normal momentum transfer factor, the angle of attack and the speed ratio.

Source: J. R. Stalder and V. J. Zurick, *Theoretical Aerodynamic Characteristics of Bodies in a
Free-Molecule-Flow Field*, NACA Technical Note 2423 (1951), Summary, Introduction and the
Appendix, flat-plate equations (A1)–(A4).
-/

@[expose] public section

namespace Domains.Physics.FluidMechanics.FreeMolecularFlatPlate

open MeasureTheory ProbabilityTheory Real

/-- **Free-molecular flat-plate drag and lift coefficients.** Drag and lift coefficients of a
flat plate in a collisionless Maxwellian stream, normalized by dynamic pressure times the
one-sided plate area. For positive speed ratio `s`, the normal velocity divided by stream speed
is `sin α + t / s`, where `t` has the thermal normal-component law `gaussianReal 0 (1 / 2)`,
with density `exp (-t ^ 2) / sqrt π`. The signed flux from the two faces is `w * |w|`.
Tangential momentum is retained; the normal momentum transfer factor `κ` is `2` for specular
reflection and `1` for destruction of normal momentum. -/
noncomputable def freeMolecularFlatPlateCoefficients (κ α s : ℝ) : ℝ × ℝ :=
  let normal := 2 * κ * ∫ t : ℝ,
    (sin α + t / s) * |sin α + t / s| ∂gaussianReal 0 (1 / 2)
  (normal * sin α, normal * cos α)

end Domains.Physics.FluidMechanics.FreeMolecularFlatPlate
