/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Free-molecular flat-plate coefficients in the hypersonic limit -/

namespace WantedExt.Physics

open Filter MeasureTheory ProbabilityTheory Real Topology

/-- Drag and lift coefficients of a flat plate in a collisionless Maxwellian stream, normalized
by dynamic pressure times the one-sided plate area. For positive speed ratio `s`, the normal
velocity divided by stream speed is `sin α + t / s`, where `t` has the thermal normal-component
law `gaussianReal 0 (1 / 2)`, with density `exp (-t ^ 2) / sqrt π`. The signed flux from the two
faces is `w * |w|`. Tangential momentum is retained; the normal momentum transfer factor `κ` is
`2` for specular reflection and `1` for destruction of normal momentum. -/
public noncomputable def freeMolecularFlatPlateCoefficients (κ α s : ℝ) : ℝ × ℝ :=
  let normal := 2 * κ * ∫ t : ℝ,
    (sin α + t / s) * |sin α + t / s| ∂gaussianReal 0 (1 / 2)
  (normal * sin α, normal * cos α)

/-- For `0 ≤ α ≤ π / 2`, the specular free-molecular flat-plate drag and lift coefficients tend
as the speed ratio tends to infinity to `4 * sin α ^ 3` and `4 * sin α ^ 2 * cos α`.
The limiting lift-to-drag ratio is `cot α` for positive angle, including `π / 2`; at zero angle
both limiting coefficients vanish and the ratio is undefined, represented by `none`.
Destroying normal momentum while retaining tangential velocity gives half the specular limits,
as in Newtonian impact theory.

The finite-speed model uses a Maxwellian thermal velocity superimposed on the stream velocity,
with the most probable thermal speed as velocity unit and both plate faces exposed to the same
stream. Density, stream speed and one-sided area are positive; their factors cancel in the
normalization by `ρ * U ^ 2 * A / 2`. The pair's components are drag and lift, respectively.

Source: J. R. Stalder and V. J. Zurick, *Theoretical Aerodynamic Characteristics of Bodies in a
Free-Molecule-Flow Field*, NACA Technical Note 2423 (1951), Summary, Introduction and Appendix A,
flat-plate equations (A3)–(A4). -/
public theorem_wanted free_molecular_flat_plate_hypersonic_limit (α : ℝ)
    (hα0 : 0 ≤ α) (hαπ : α ≤ π / 2) :
    let specular := freeMolecularFlatPlateCoefficients 2 α
    let impact := freeMolecularFlatPlateCoefficients 1 α
    let dragLimit := 4 * sin α ^ 3
    let liftLimit := 4 * sin α ^ 2 * cos α
    let ratio : Option ℝ := if dragLimit = 0 then none else some (liftLimit / dragLimit)
    Tendsto (fun s => (specular s).1) atTop (𝓝 dragLimit) ∧
    Tendsto (fun s => (specular s).2) atTop (𝓝 liftLimit) ∧
    (0 < α → ratio = some (cot α)) ∧
    (α = 0 → dragLimit = 0 ∧ liftLimit = 0 ∧ ratio = none) ∧
    Tendsto (fun s => (impact s).1) atTop (𝓝 (dragLimit / 2)) ∧
    Tendsto (fun s => (impact s).2) atTop (𝓝 (liftLimit / 2))

end WantedExt.Physics
