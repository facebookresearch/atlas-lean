/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Thermodynamics.RelativeActivityPotential
public import PhyslibExt.Chemistry.SolutionComposition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace WantedExt.Chemistry

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential
open _root_.Chemistry.SolutionComposition

/-- For a completely dissociated strong electrolyte with positive integral stoichiometries
`νPlus`, `νMinus`, oppositely signed integer charges and electroneutrality, the mean ionic
coefficient and molality are the stoichiometrically weighted geometric means, and the mean
activity is
`γMean * mMean / m₀`. The coefficient also satisfies the weighted logarithmic formula.

All quantities use consistent molality units at standard pressure (pressure factor one),
with positive solvent mass, reference molality, gas constant and absolute temperature.
Complete dissociation is encoded by the ion amount balances; nonnegative extra ion amounts
allow other electrolytes to supply common ions. The geometric means always use actual ion
molalities. If both extra amounts vanish, the mean molality is the stoichiometric factor
times the solute molality. The solute and its standard potential are the corresponding
stoichiometric sums of the single-ion potentials in one phase and compatible standard states.
Thus `μB = μB₀ + ν * R * T * log aMean` and the neutral solute activity is `aMean ^ ν`.

Experimental measurability is expressed as identifiability from neutral-solute activity and
known ion molalities: these recover `γMean`, but both single-ion coefficients can vary
while preserving the neutral activity product. This does not invoke measure-theoretic
measurability or claim a measurement of an individual single-ion potential.

Sources: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., §10.3,
Eqs. (10.3.3)–(10.3.11), and the multisolute example in §10.3.2;
E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book),
3rd ed., RSC, 2007, §2.13, p. 70, notes 3–5, doi:10.1039/9781847557889. -/
public theorem_wanted mean_ionic_activity_coefficient
    (νPlus νMinus : ℕ) (zPlus zMinus : ℤ)
    (nB nPlus nMinus nExtraPlus nExtraMinus mSolvent m₀ γPlus γMinus : ℝ)
    (μPlus μMinus μPlus₀ μMinus₀ μB μB₀ R T F φ : ℝ)
    (hνPlus : 0 < νPlus) (hνMinus : 0 < νMinus) (hzPlus : 0 < zPlus) (hzMinus : zMinus < 0)
    (hNeutral : (νPlus : ℤ) * zPlus + (νMinus : ℤ) * zMinus = 0)
    (hnB : 0 < nB) (hmSolvent : 0 < mSolvent) (hm₀ : 0 < m₀)
    (hExtraPlus : 0 ≤ nExtraPlus) (hExtraMinus : 0 ≤ nExtraMinus)
    (hDissociationPlus : nPlus = (νPlus : ℝ) * nB + nExtraPlus)
    (hDissociationMinus : nMinus = (νMinus : ℝ) * nB + nExtraMinus)
    (hγPlus : 0 < γPlus) (hγMinus : 0 < γMinus) (hR : 0 < R) (hT : 0 < T) (hF : 0 < F)
    (hCoefficientPlus : γPlus = molalityActivityCoefficient
      (relativeActivity μPlus μPlus₀ R T F zPlus φ) (molality nPlus mSolvent) m₀)
    (hCoefficientMinus : γMinus = molalityActivityCoefficient
      (relativeActivity μMinus μMinus₀ R T F zMinus φ) (molality nMinus mSolvent) m₀)
    (hPotential : μB = (νPlus : ℝ) * μPlus + (νMinus : ℝ) * μMinus)
    (hStandard : μB₀ = (νPlus : ℝ) * μPlus₀ + (νMinus : ℝ) * μMinus₀) :
    let ν := νPlus + νMinus
    let mPlus := molality nPlus mSolvent
    let mMinus := molality nMinus mSolvent
    let mB := molality nB mSolvent
    let γMean := (γPlus ^ νPlus * γMinus ^ νMinus) ^ (1 / (ν : ℝ))
    let mMean := (mPlus ^ νPlus * mMinus ^ νMinus) ^ (1 / (ν : ℝ))
    let aMean := γMean * mMean / m₀
    let aB := relativeActivity μB μB₀ R T F 0 φ
    0 < mPlus ∧ 0 < mMinus ∧ 0 < mB ∧ 0 < γMean ∧ 0 < mMean ∧ 0 < aMean ∧
    relativeActivity μPlus μPlus₀ R T F zPlus φ = γPlus * mPlus / m₀ ∧
    relativeActivity μMinus μMinus₀ R T F zMinus φ = γMinus * mMinus / m₀ ∧
    Real.log γMean =
      ((νPlus : ℝ) * Real.log γPlus + (νMinus : ℝ) * Real.log γMinus) / (ν : ℝ) ∧
    (nExtraPlus = 0 → nExtraMinus = 0 →
      mPlus = (νPlus : ℝ) * mB ∧ mMinus = (νMinus : ℝ) * mB ∧
      mMean = ((νPlus : ℝ) ^ νPlus * (νMinus : ℝ) ^ νMinus) ^ (1 / (ν : ℝ)) * mB) ∧
    μB = μB₀ + (ν : ℝ) * R * T * Real.log aMean ∧
    aB = aMean ^ ν ∧
    aB = (γPlus * mPlus / m₀) ^ νPlus * (γMinus * mMinus / m₀) ^ νMinus ∧
    γMean = aB ^ (1 / (ν : ℝ)) * m₀ / mMean ∧
    (∀ γPlus' γMinus' : ℝ, 0 < γPlus' → 0 < γMinus' →
      (γPlus' * mPlus / m₀) ^ νPlus * (γMinus' * mMinus / m₀) ^ νMinus = aB →
      (γPlus' ^ νPlus * γMinus' ^ νMinus) ^ (1 / (ν : ℝ)) = γMean) ∧
    (∃ γPlus' γMinus' : ℝ,
      0 < γPlus' ∧ 0 < γMinus' ∧ γPlus' ≠ γPlus ∧ γMinus' ≠ γMinus ∧
      (γPlus' * mPlus / m₀) ^ νPlus * (γMinus' * mMinus / m₀) ^ νMinus = aB)

end WantedExt.Chemistry
