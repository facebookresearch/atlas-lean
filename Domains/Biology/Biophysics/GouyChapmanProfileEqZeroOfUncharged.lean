/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.GouyChapman
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The uncharged Gouy–Chapman surface

Defines the Gouy–Chapman profile and proves that zero surface charge gives zero reduced charge,
zero branch parameter, and an identically zero profile.

Sources: G. Gouy, "Sur la constitution de la charge électrique à la surface d'un électrolyte",
Journal de Physique Théorique et Appliquée 9 (1910) 457–468;
D. L. Chapman, "A contribution to the theory of electrocapillarity", Philosophical Magazine 25
(1913) 475–481; A. Tokmakoff, *Concepts in Biophysical Chemistry*
(open textbook, University of Chicago, LibreTexts), Section 6.7 (the derivation stated here).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.GouyChapmanWanted


/-- The **Gouy–Chapman profile** `Φ(X) = 2 ln((1 + g e^{-X}) / (1 - g e^{-X}))`. -/
noncomputable def gcProfile (g X : ℝ) : ℝ :=
  2 * Real.log ((1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X)))

/-- **The uncharged surface** (Tokmakoff, Section 6.7): for any `e, ε, k_B, T, C₀` and `σ = 0`,
`h = 0`, hence `g = h / (2 + √(4 + h²)) = 0` and the profile `gcProfile 0` vanishes identically.

Source: Tokmakoff, Section 6.7. -/
public theorem profile_eq_zero_of_uncharged (e ε kB T C₀ : ℝ) :
    reducedCharge e ε kB T C₀ 0 = 0 ∧
      reducedCharge e ε kB T C₀ 0 / (2 + Real.sqrt (4 + reducedCharge e ε kB T C₀ 0 ^ 2)) = 0 ∧
      ∀ X, gcProfile 0 X = 0
    := by
  simp [reducedCharge, gcProfile]

end WantedExt.Biology.Biophysics.GouyChapmanWanted
