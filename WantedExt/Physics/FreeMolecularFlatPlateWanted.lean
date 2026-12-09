/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Physics.FluidMechanics.FreeMolecularFlatPlate

/-! # Free-molecular flat-plate coefficients in the hypersonic limit -/

namespace WantedExt.Physics

open Filter MeasureTheory ProbabilityTheory Real Topology
open Domains.Physics.FluidMechanics.FreeMolecularFlatPlate

/-- For `0 ≤ α ≤ π / 2`, the specular free-molecular flat-plate drag and lift coefficients tend
as the speed ratio tends to infinity to `4 * sin α ^ 3` and `4 * sin α ^ 2 * cos α`.
The limiting lift-to-drag ratio is `cot α` for positive angle, including `π / 2`; at zero angle
both limiting coefficients vanish and the ratio is undefined, represented by `none`.
Destroying normal momentum while retaining tangential velocity gives half the specular limits,
as in Newtonian impact theory.

The finite-speed model uses a Maxwellian thermal velocity superimposed on the stream velocity,
with the most probable thermal speed as velocity unit and both plate faces exposed to the same
stream. The pair's components are drag and lift, respectively.

Source: J. R. Stalder and V. J. Zurick, *Theoretical Aerodynamic Characteristics of Bodies in a
Free-Molecule-Flow Field*, NACA Technical Note 2423 (1951), Summary and Introduction (the
free-molecule model and the speed ratio), "Force Due to Molecular Reflection Analogous to
Hypersonic Flow" (half the specular coefficients), "Discussion and Results: Flat Plate" (the
limits as the speed ratio tends to infinity, and the lift-drag ratio `cot α`), and the Appendix,
flat-plate equations (A1)–(A4). -/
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
