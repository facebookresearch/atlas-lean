/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Amounts.MolarMassComposition
public import PhyslibExt.Chemistry.SolutionComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A salinity-based two-endmember tracer residual

Two source waters of distinct salinity determine, from a bottle's salinity, the fraction of
each source in the bottle. The salinity-based prediction of a second, conservative tracer is the
fraction-weighted mean of the source concentrations, and the mixing residual is the observed
concentration minus that prediction. The fractions are the two-weight inverse of
`Chemistry.Amounts.twoIsotope_weights_eq` with the source salinities as the two endpoints.

## References

* H. A. Dijkstra, *Dynamical Oceanography*, ch. 1, exercise 1.1(a–b), “Mixing”.
* Segar, *Introduction to Ocean Sciences*, 6th ed., §8.15.
-/

@[expose] public section

namespace Domains.EarthScience

/-- **Salinity by mass.** Salinity in g/kg is 1000 times the dissolved salt mass divided by the
total sample mass, both in the same mass unit. The intended domain has positive total sample
mass. -/
noncomputable def salinityByMass (saltMass sampleMass : ℝ) : ℝ :=
  1000 * Chemistry.SolutionComposition.massFraction saltMass sampleMass

/-- **Salinity-inferred fraction of source water B.** For distinct source salinities `S_A` and
`S_B`, the dimensionless B fraction inferred from bottle salinity `S` is
`(S - S_A) / (S_B - S_A)`. -/
noncomputable def salinityFractionB (S_A S_B S : ℝ) : ℝ :=
  (S - S_A) / (S_B - S_A)

/-- **Two-endmember salinity fractions and tracer residual.** Two specified source waters with
salinities `S_A < S_B` and a bottle with `S_A ≤ S ≤ S_B` determine `f_B = (S - S_A) / (S_B - S_A)`
and `f_A = 1 - f_B`. The fractions lie in `[0, 1]`, sum to one, reproduce the salinity, and are
uniquely determined by the normalized salinity balance. The conservative tracer prediction is
`C_mix = (1 - f_B) * C_A + f_B * C_B`, and the mixing residual is `R = C_obs - C_mix`; `R < 0` means
that the observation is below the prediction.

All masses below are in kilograms; each salt mass is divided by its corresponding total seawater
sample mass through `Chemistry.SolutionComposition.massFraction`, then multiplied by 1000 to obtain
g/kg. Positive sample masses exclude empty samples. Tracer amounts use one common amount unit, so
all three concentrations, the prediction, and the residual use that unit per kilogram of the same
samples. Fractions are dimensionless. The observed tracer does not enter either fraction or the
prediction. This is ideal conservative salinity, not conductivity or Practical Salinity. No
equal-density or volume-additivity assumption is made. A negative residual does not assert a
negative concentration or a removal rate.

Sources: H. A. Dijkstra, *Dynamical Oceanography*, ch. 1, exercise 1.1(a–b), “Mixing,” solution v2,
https://www.staff.science.uu.nl/~dijks101/DO/solution_1.1.pdf, using the initial mass and salt
balances before the equal-density approximation; *Application of multi-regression machine learning
algorithms to solve ocean water mass mixing in the Atlantic Ocean*, Introduction,
https://doi.org/10.3389/fmars.2022.904492, for the mixing-plus-residual equation and conservative
balance, specialized to two fixed sources with independently specified tracer values; Segar,
*Introduction to Ocean Sciences*, 6th ed., §8.15, https://geo.libretexts.org/@go/page/45577, for the
conservative-property interpretation. The prediction treats tracer amount as conserved; the observed
tracer amount is unrestricted. -/
theorem salinity_two_endmember_tracer_residual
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
 := by
  dsimp only
  set S_A := salinityByMass salt_A mass_A
  set S_B := salinityByMass salt_B mass_B
  set S := salinityByMass salt mass
  have hne : S_B ≠ S_A := ne_of_gt hAB
  obtain ⟨hsum, hmean⟩ := Chemistry.Amounts.twoIsotope_mean_of_weights S hne
  obtain ⟨h0, h1⟩ := Chemistry.Amounts.twoIsotope_weights_nonneg hAB hAS hSB
  have hfB : salinityFractionB S_A S_B S = (S - S_A) / (S_B - S_A) := rfl
  rw [hfB]
  set f := (S - S_A) / (S_B - S_A)
  set g := (S_B - S) / (S_B - S_A)
  have hfa : 1 - f = g := by linear_combination (-1 : ℝ) * hsum
  refine ⟨h0, by linarith, by linarith, by linarith, by ring, ?_, ?_, sub_neg⟩
  · rw [hfa]
    linear_combination (-1 : ℝ) * hmean
  · intro w_A w_B hw hS
    obtain ⟨h₁, h₂⟩ := Chemistry.Amounts.twoIsotope_weights_eq (w₁ := w_B) (w₂ := w_A) (μ := S)
      (by linarith) hne (by linear_combination hS)
    exact ⟨h₁, h₂.trans hfa.symm⟩

end Domains.EarthScience
