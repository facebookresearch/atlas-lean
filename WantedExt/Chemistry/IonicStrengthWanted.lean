/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Field
public import PhyslibExt.Chemistry.SolutionComposition

/-! # Ionic strength on the molality and concentration bases -/

namespace WantedExt.Chemistry

open scoped BigOperators

/-- Half the sum of species concentrations weighted by squared integer charge numbers. -/
public noncomputable def ionicStrength {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℤ) : ℝ :=
  1 / 2 * ∑ i, w i * (z i : ℝ) ^ 2

/-- Ionic strength is `I_m = (1 / 2) * ∑ i, m_i * z_i²` on the molality basis and
`I_c = (1 / 2) * ∑ i, c_i * z_i²` on the amount-concentration basis. Here `ι` indexes all
ion species and is assumed finite to interpret these as finite sums. Species amounts are
nonnegative, solvent mass and solution volume are positive, and ion charges are nonzero
integers. The concentrations use `Chemistry.SolutionComposition.molality` and
`Chemistry.SolutionComposition.molarity`.

Numerical coordinates use consistent units: amounts in mol, solvent mass in kg, and solution
volume in either m³ or dm³ throughout. Thus `I_m` has units mol kg⁻¹ and `I_c` has units
mol m⁻³ or mol dm⁻³, respectively. Dimensions are not tracked by the types.

A zero charge contributes zero; this is contextual and is not a separate formal clause.
Complete dissociation of a single electrolyte with positive
stoichiometric coefficients and an electrically neutral formula unit gives
`I_m = (1 / 2) * m * (νPlus * zPlus² + νMinus * zMinus²)`;
uni-univalent and symmetric divalent electrolytes with coefficients one give `m` and `4 * m`.
The dilute-solution relations `c_i ≈ ρ * m_i` and `I_c ≈ ρ * I_m` are approximations.
The last clause records only the exact algebraic consequence under an explicit exact
proportionality hypothesis; it does not assert a dilute-solution approximation model.

Sources: E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry*
(IUPAC Green Book), 3rd edition, RSC, 2007, Section 2.13, p. 70, note 2,
DOI: 10.1039/9781847557889; IUPAC Gold Book, entry “ionic strength”,
DOI: 10.1351/goldbook.I03180; H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition,
Section 10.5, following Eq. 10.5.2. -/
public theorem_wanted ionicStrength_spec {ι : Type*} [Fintype ι]
    (n : ι → ℝ) (z : ι → ℤ) (mSolvent V : ℝ)
    (hn : ∀ i, 0 ≤ n i) (hz : ∀ i, z i ≠ 0)
    (hmSolvent : 0 < mSolvent) (hV : 0 < V) :
    let m : ι → ℝ := fun i => _root_.Chemistry.SolutionComposition.molality (n i) mSolvent
    let c : ι → ℝ := fun i => _root_.Chemistry.SolutionComposition.molarity (n i) V
    (∀ i, 0 ≤ m i ∧ 0 ≤ c i) ∧
    ionicStrength m z = 1 / 2 * (∑ i, m i * (z i : ℝ) ^ 2) ∧
    ionicStrength c z = 1 / 2 * (∑ i, c i * (z i : ℝ) ^ 2) ∧
    (∀ (b : ℝ), 0 ≤ b →
      (∀ (νPlus νMinus : ℕ) (zPlus zMinus : ℤ),
        0 < νPlus → 0 < νMinus → 0 < zPlus → zMinus < 0 →
        (νPlus : ℤ) * zPlus + (νMinus : ℤ) * zMinus = 0 →
        ionicStrength
            (fun i : Bool => if i then (νPlus : ℝ) * b else (νMinus : ℝ) * b)
            (fun i : Bool => if i then zPlus else zMinus) =
          1 / 2 * b * ((νPlus : ℝ) * (zPlus : ℝ) ^ 2 + (νMinus : ℝ) * (zMinus : ℝ) ^ 2)) ∧
      ionicStrength (fun _ : Bool => b) (fun i : Bool => if i then 1 else -1) = b ∧
      ionicStrength (fun _ : Bool => b) (fun i : Bool => if i then 2 else -2) = 4 * b) ∧
    (∀ ρ : ℝ, 0 < ρ → (∀ i, c i = ρ * m i) →
      ionicStrength c z = ρ * ionicStrength m z)

end WantedExt.Chemistry
