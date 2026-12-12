/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Defs

/-! # Spherical capillarity free energy of a nucleus -/

namespace WantedExt.Chemistry

open scoped NNReal

/-- The spherical capillarity free energy of a nucleus of radius `r ≥ 0` is
`W r = (4 / 3) * π * r ^ 3 * ΔGv + 4 * π * r ^ 2 * γ`, where the constant bulk
free-energy change per unit volume satisfies `ΔGv < 0` and the constant isotropic
interfacial free energy per unit area satisfies `γ > 0`. The radius zero represents
no nucleus, with `W 0 = 0`.

The model assumes a homogeneous host at fixed temperature and pressure, with no
strain-energy or compositional-depletion correction. Homogeneity excludes foreign
surfaces, impurities, and other preferred nucleation sites; isotropy means that `γ`
is independent of interface orientation. All numerical values use consistent units:
`r` is a length, `ΔGv` is energy per volume, `γ` is energy per area, and `W r` is energy.

Source: University of Cambridge DoITPoMS, *Avoidance of Crystallization in Biological
Systems*, "Nucleation and crystallization", displayed free-energy formula for a spherical
ice nucleus in pure water, https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php. -/
public def_wanted sphericalCapillarityFreeEnergy (ΔGv γ : ℝ)
    (hΔGv : ΔGv < 0) (hγ : 0 < γ) :
    { W : ℝ≥0 → ℝ //
      (∀ r : ℝ≥0, W r = (4 / 3) * Real.pi * (r : ℝ) ^ 3 * ΔGv +
        4 * Real.pi * (r : ℝ) ^ 2 * γ) ∧ W 0 = 0 }

end WantedExt.Chemistry
