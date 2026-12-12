/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Unscreened perimeter length and acinus Péclet number

Oxygen membrane permeability (`membranePermeability`), unscreened perimeter
length (`unscreenedPerimeterLength`) and acinus Péclet number
(`acinusPecletNumber`), with the main theorem
(`unscreened_perimeter_length_and_acinus_peclet_number`): for positive oxygen
diffusivities `D_air` in air and `D_water` in the membrane, positive membrane
thickness `τ` and positive dimensionless water/gas partition coefficient `β`,
membrane permeability is `W = β * D_water / τ` and unscreened perimeter length
is `Λ = D_air / W = D_air * τ / (β * D_water)`; at generation `Z ≤ Z_max`, with
mean air velocity `U Z ≥ 0` and positive mean acinar duct length `ductLength`,
the acinus Péclet number is
`P_a = U Z * (Z_max - Z) * ductLength / D_air`. The permeability, definitional
perimeter-length and Péclet-number equalities hold by definition; the
closed-form perimeter length follows by clearing denominators, using
`β ≠ 0`, `D_water ≠ 0` and `τ ≠ 0`.

Source: B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too
small: A physical scale for the design of the mammalian pulmonary acinus",
Proceedings of the National Academy of Sciences 99(16) (2002), 10411–10416,
https://doi.org/10.1073/pnas.122352499, sections "The Phenomenon of Diffusion
Screening in Acinar Airways" and "The Acinus Peclet Number and the Allometric
Behavior of the Metabolic Rates".
-/

@[expose] public section

namespace WantedExt.Biology.UnscreenedPerimeterLengthAcinusPecletNumberWanted

/-- The oxygen membrane permeability `W = β * D_water / τ`, for dimensionless water/gas partition
coefficient `β` (molecules per unit water volume per molecule per unit gas volume), oxygen
diffusivity `D_water` in the membrane and membrane thickness `τ`. Here every parameter is a real
number and a quotient with zero denominator is read as `0`, so `W = 0` when `τ = 0`.

Source: B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too small: A physical
scale for the design of the mammalian pulmonary acinus", Proceedings of the National Academy of
Sciences 99(16) (2002), 10411–10416, https://doi.org/10.1073/pnas.122352499, section "The
Phenomenon of Diffusion Screening in Acinar Airways". -/
noncomputable def membranePermeability (β D_water τ : ℝ) : ℝ :=
  β * D_water / τ

/-- The unscreened perimeter length `Λ = D_air / W`, for oxygen diffusivity `D_air` in air and
membrane permeability `W = membranePermeability β D_water τ = β * D_water / τ`. Here every
parameter is a real number and a quotient with zero denominator is read as `0`, so `Λ = 0` when
`W = 0`.

Source: B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too small: A physical
scale for the design of the mammalian pulmonary acinus", Proceedings of the National Academy of
Sciences 99(16) (2002), 10411–10416, https://doi.org/10.1073/pnas.122352499, section "The
Phenomenon of Diffusion Screening in Acinar Airways". -/
noncomputable def unscreenedPerimeterLength (D_air β D_water τ : ℝ) : ℝ :=
  D_air / membranePermeability β D_water τ

/-- The acinus Péclet number `P_a = U Z * (Z_max - Z) * ductLength / D_air` at generation `Z`, with
last generation `Z_max`, mean air velocity `U Z` at generation `Z`, mean acinar duct length
`ductLength` and oxygen diffusivity `D_air` in air. Here `Z_max - Z` is natural-number subtraction,
which is `0` when `Z > Z_max`, and a quotient with zero denominator is read as `0`, so `P_a = 0`
when `D_air = 0`.

Source: B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too small: A physical
scale for the design of the mammalian pulmonary acinus", Proceedings of the National Academy of
Sciences 99(16) (2002), 10411–10416, https://doi.org/10.1073/pnas.122352499, section "The Acinus
Peclet Number and the Allometric Behavior of the Metabolic Rates". -/
noncomputable def acinusPecletNumber (D_air : ℝ) (U : ℕ → ℝ)
    (Z Z_max : ℕ) (ductLength : ℝ) : ℝ :=
  U Z * ((Z_max - Z : ℕ) : ℝ) * ductLength / D_air

set_option linter.unusedVariables false in
/-- For positive oxygen diffusivities `D_air` in air and `D_water` in the membrane,
positive membrane thickness `τ` and positive dimensionless water/gas partition coefficient
`β` (molecules per unit water volume per molecule per unit gas volume), membrane permeability
is `W = β * D_water / τ` and unscreened perimeter length is
`Λ = D_air / W = D_air * τ / (β * D_water)`.

At generation `Z ≤ Z_max`, with mean air velocity `U Z ≥ 0` and positive mean acinar duct
length `ductLength`, the acinus Péclet number is
`P_a = U Z * (Z_max - Z) * ductLength / D_air`. It compares convection with diffusion over
an approximate remaining distance `(Z_max - Z) * ductLength` to the end of the alveolar sacs.

Source: B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too small:
A physical scale for the design of the mammalian pulmonary acinus", Proceedings of the
National Academy of Sciences 99(16) (2002), 10411–10416, https://doi.org/10.1073/pnas.122352499,
sections "The Phenomenon of Diffusion Screening in Acinar Airways" and "The Acinus Peclet
Number and the Allometric Behavior of the Metabolic Rates". -/
public theorem unscreened_perimeter_length_and_acinus_peclet_number
    {D_air β D_water τ ductLength : ℝ} {U : ℕ → ℝ} {Z Z_max : ℕ}
    (hD_air : 0 < D_air) (hβ : 0 < β) (hD_water : 0 < D_water) (hτ : 0 < τ)
    (hZ : Z ≤ Z_max) (hU : 0 ≤ U Z) (hDuctLength : 0 < ductLength) :
    membranePermeability β D_water τ = β * D_water / τ ∧
    unscreenedPerimeterLength D_air β D_water τ =
      D_air / membranePermeability β D_water τ ∧
    unscreenedPerimeterLength D_air β D_water τ = D_air * τ / (β * D_water) ∧
    acinusPecletNumber D_air U Z Z_max ductLength =
      U Z * ((Z_max - Z : ℕ) : ℝ) * ductLength / D_air := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  unfold unscreenedPerimeterLength membranePermeability
  have hβ' : β ≠ 0 := ne_of_gt hβ
  have hD_water' : D_water ≠ 0 := ne_of_gt hD_water
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  field_simp

end WantedExt.Biology.UnscreenedPerimeterLengthAcinusPecletNumberWanted
