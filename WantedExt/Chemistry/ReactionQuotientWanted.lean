/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Thermodynamics.RelativeActivityPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Chemistry

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-- The dimensionless reaction quotient for a finite set of species. Stoichiometric numbers
are positive for products and negative for reactants; activities are relative to chosen
standard states and are physically positive. -/
noncomputable def reactionQuotient {ι : Type*} [Fintype ι] (ν a : ι → ℝ) : ℝ :=
  ∏ i, (a i) ^ (ν i)

/-- Equilibrium with respect to the reaction, expressed using molar electrochemical potentials.
This does not assert equilibrium with respect to every other possible process. -/
def IsReactionEquilibrium {ι : Type*} [Fintype ι] (ν μ : ι → ℝ) : Prop :=
  ∑ i, ν i * μ i = 0

/-- The thermodynamic constant at temperature `T` for the reaction and chosen standard
chemical potentials `μ₀`. Its identification with an equilibrium quotient requires the
charge and phase-potential conditions in `reactionQuotient_spec`. -/
noncomputable def thermodynamicEquilibriumConstant {ι : Type*} [Fintype ι]
    (ν μ₀ : ι → ℝ) (R T : ℝ) : ℝ :=
  Real.exp (-(∑ i, ν i * μ₀ i) / (R * T))

/-- Reaction quotient and thermodynamic equilibrium constant for finitely many species,
with real stoichiometric numbers and positive dimensionless relative activities.

The quotient is the product of activities to their stoichiometric powers, and its logarithm
is the stoichiometric sum of their logarithms. Activities may depend on temperature,
pressure, composition and reaction progress. Equal participating activities give equal
quotients; a change in their weighted logarithmic sum changes the quotient.

At reaction equilibrium, charge conservation and a common electric potential for all
participating charged species identify the quotient with `thermodynamicEquilibriumConstant`.
The electrical correction displayed without these conditions explains the dependence on
potential difference for transfer of an ion. In the transfer clause the two phases have the
same standard potential and the same electrochemical potential, hence transfer equilibrium.

Scaling the reaction by a positive real number raises both the quotient and constant to
that power. Changing standard states multiplies both by the displayed factor; the constant
and any compared standard reaction potential must use the same `μ₀`. Here `μ₀` is prescribed
at the given temperature, so the electrical cancellation leaves no composition, pressure,
or phase-potential parameter in the constant.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition,
§11.8.1, Eqs. (11.8.4)–(11.8.9):
https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant
-/
theorem_wanted reactionQuotient_spec {ι : Type*} [Fintype ι]
    (ν μ₀ : ι → ℝ) (z : ι → ℤ) (R T F : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) :
    (∀ (a : ι → ℝ), (∀ i, 0 < a i) →
      0 < reactionQuotient ν a ∧
      Real.log (reactionQuotient ν a) = ∑ i, ν i * Real.log (a i) ∧
      (∀ (b : ι → ℝ), (∀ i, 0 < b i) →
        (reactionQuotient ν b = reactionQuotient ν a ↔
          ∑ i, ν i * Real.log (b i) = ∑ i, ν i * Real.log (a i))) ∧
      (∀ (b : ι → ℝ), (∀ i, ν i ≠ 0 → b i = a i) →
        reactionQuotient ν b = reactionQuotient ν a) ∧
      (∀ (c : ℝ), 0 < c →
        reactionQuotient (fun i ↦ c * ν i) a = (reactionQuotient ν a) ^ c)) ∧
    (∀ (μ φ : ι → ℝ),
      let a := fun i ↦ relativeActivity (μ i) (μ₀ i) R T F (z i) (φ i)
      IsReactionEquilibrium ν μ →
        reactionQuotient ν a = thermodynamicEquilibriumConstant ν μ₀ R T *
          Real.exp (-(F * ∑ i, ν i * (z i : ℝ) * φ i) / (R * T)) ∧
        ((∑ i, ν i * (z i : ℝ) = 0) →
          (∃ φ₀ : ℝ, ∀ i, ν i ≠ 0 → z i ≠ 0 → φ i = φ₀) →
          thermodynamicEquilibriumConstant ν μ₀ R T = reactionQuotient ν a)) ∧
    (∀ (c : ℝ), 0 < c →
      thermodynamicEquilibriumConstant (fun i ↦ c * ν i) μ₀ R T =
        (thermodynamicEquilibriumConstant ν μ₀ R T) ^ c) ∧
    (∀ (μ₀' : ι → ℝ),
      thermodynamicEquilibriumConstant ν μ₀' R T =
        thermodynamicEquilibriumConstant ν μ₀ R T *
          Real.exp ((∑ i, ν i * (μ₀ i - μ₀' i)) / (R * T))) ∧
    (∀ (μ φ μ₀' : ι → ℝ),
      reactionQuotient ν (fun i ↦ relativeActivity (μ i) (μ₀' i) R T F (z i) (φ i)) =
        reactionQuotient ν (fun i ↦ relativeActivity (μ i) (μ₀ i) R T F (z i) (φ i)) *
          Real.exp ((∑ i, ν i * (μ₀ i - μ₀' i)) / (R * T))) ∧
    (∀ (zIon : ℤ), zIon ≠ 0 → ∀ (μIon μStd φ₁ φ₂ : ℝ),
      relativeActivity μIon μStd R T F zIon φ₂ /
          relativeActivity μIon μStd R T F zIon φ₁ =
        Real.exp (-((zIon : ℝ) * F * (φ₂ - φ₁)) / (R * T)) ∧
      Function.Injective (fun δ : ℝ ↦ Real.exp (-((zIon : ℝ) * F * δ) / (R * T))))

end WantedExt.Chemistry
