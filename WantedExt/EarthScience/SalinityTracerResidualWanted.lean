/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.SolutionComposition

namespace WantedExt.EarthScience

/-- Salinity in g/kg from dissolved salt mass and total sample mass in the same mass unit.
The intended domain has positive total sample mass. -/
public noncomputable def salinityByMass (saltMass sampleMass : ℝ) : ℝ :=
  1000 * Chemistry.SolutionComposition.massFraction saltMass sampleMass

/-- For distinct source salinities `S_A` and `S_B`, the dimensionless B fraction inferred
from bottle salinity `S` is `(S - S_A) / (S_B - S_A)`. -/
public noncomputable def salinityFractionB (S_A S_B S : ℝ) : ℝ :=
  (S - S_A) / (S_B - S_A)

/-- Two specified source waters with salinities `S_A < S_B` and a bottle with
`S_A ≤ S ≤ S_B` determine `f_B = (S - S_A) / (S_B - S_A)` and `f_A = 1 - f_B`.
The fractions lie in `[0, 1]`, sum to one, reproduce the salinity, and are uniquely determined
by the normalized salinity balance. The conservative tracer prediction is
`C_mix = (1 - f_B) * C_A + f_B * C_B`, and the mixing residual is `R = C_obs - C_mix`;
`R < 0` means that the observation is below the prediction.

All masses below are in kilograms; each salt mass is divided by its corresponding total
seawater sample mass through `Chemistry.SolutionComposition.massFraction`, then multiplied
by 1000 to obtain g/kg. Positive sample masses exclude empty samples. Tracer amounts use one
common amount unit, so all three concentrations, the prediction, and the residual use that
unit per kilogram of the same samples. Fractions are dimensionless. The observed tracer
does not enter either fraction or the prediction. This is ideal conservative salinity,
not conductivity or Practical Salinity. No equal-density or volume-additivity assumption
is made. A negative residual does not assert a negative concentration or a removal rate.

Sources: H. A. Dijkstra, *Dynamical Oceanography*, ch. 1, exercise 1.1(a–b), “Mixing,”
solution v2, https://www.staff.science.uu.nl/~dijks101/DO/solution_1.1.pdf, using the initial
mass and salt balances before the equal-density approximation; *Application of
multi-regression machine learning algorithms to solve ocean water mass mixing in the
Atlantic Ocean*, Introduction, https://doi.org/10.3389/fmars.2022.904492, for the
mixing-plus-residual equation and conservative balance, specialized to two fixed sources
with independently specified tracer values; Segar, *Introduction to Ocean Sciences*,
6th ed., §8.15, https://geo.libretexts.org/@go/page/45577, for the conservative-property
interpretation. The prediction treats tracer amount as conserved; the observed tracer amount
is unrestricted. -/
public theorem_wanted salinity_two_endmember_tracer_residual
    (salt_A mass_A amount_A salt_B mass_B amount_B salt mass amount_obs : ℝ)
    (_hmA : 0 < mass_A) (_hmB : 0 < mass_B) (_hm : 0 < mass)
    (hAB : salinityByMass salt_A mass_A < salinityByMass salt_B mass_B)
    (hAS : salinityByMass salt_A mass_A ≤ salinityByMass salt mass)
    (hSB : salinityByMass salt mass ≤ salinityByMass salt_B mass_B) :
    let S_A := salinityByMass salt_A mass_A
    let S_B := salinityByMass salt_B mass_B
    let S := salinityByMass salt mass
    let C_A := amount_A / mass_A
    let C_B := amount_B / mass_B
    let C_obs := amount_obs / mass
    let f_B := salinityFractionB S_A S_B S
    let f_A := 1 - f_B
    let C_mix := (1 - f_B) * C_A + f_B * C_B
    let R := C_obs - C_mix
    0 ≤ f_B ∧ f_B ≤ 1 ∧ 0 ≤ f_A ∧ f_A ≤ 1 ∧
      f_A + f_B = 1 ∧ S = f_A * S_A + f_B * S_B ∧
      (∀ w_A w_B : ℝ, w_A + w_B = 1 → S = w_A * S_A + w_B * S_B →
        w_B = f_B ∧ w_A = f_A) ∧
      (R < 0 ↔ C_obs < C_mix)

end WantedExt.EarthScience
