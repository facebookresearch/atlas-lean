/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-! # Water-equivalent depth of snow, firn and ice -/

namespace WantedExt.EarthScience

/-- Liquid-water density in kg/m³, fixed at `1000` for the water-equivalent conversion. -/
@[expose]
public def waterDensity : ℝ := 1000

/-- Water-equivalent depth in metres. A present layer `some (h, ρ)` has vertical thickness
`h` in metres and mean bulk density `ρ` in kg/m³, in that order; its depth is
`ρ * h / waterDensity`. An absent layer `none` has depth zero.
The physical interpretation assumes `0 < h` and `0 < ρ`; units are not checked by Lean. -/
@[expose]
public noncomputable def waterEquivalentDepth : Option (ℝ × ℝ) → ℝ
  | none => 0
  | some (h, ρ) => ρ * h / waterDensity

/-- **Characterisation of water-equivalent depth by equal mass per area.** An absent layer has
water-equivalent depth zero. For a layer of positive vertical thickness `h` and positive mean bulk
density `ρ`, `waterEquivalentDepth (some (h, ρ))` is the unique liquid-water depth with the same
mass per horizontal area: a real depth `d` satisfies `waterDensity * d = ρ * h` if and only if it
equals that converted depth. Thickness and depth are interpreted in metres, density in kg/m³, and
mass per area in kg/m². This expresses snow, firn and ice in common water-depth units.

Source: J. G. Cogley et al., *Glossary of Glacier Mass Balance and Related Terms*
(IACS/UNESCO, 2011), §4.1, “Mass balance of a column,” figure 1, and “Water equivalent,”
printed p. 96.
https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=106 -/
public theorem_wanted water_equivalent_depth :
    waterEquivalentDepth none = 0 ∧
      ∀ (h ρ : ℝ) (hh : 0 < h) (hρ : 0 < ρ),
        ∀ d : ℝ, waterDensity * d = ρ * h ↔ d = waterEquivalentDepth (some (h, ρ))

end WantedExt.EarthScience
