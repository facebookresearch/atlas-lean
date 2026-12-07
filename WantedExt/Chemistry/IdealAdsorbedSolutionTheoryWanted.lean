/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Adsorption.ReducedSpreadingPressure
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition

/-! # Ideal adsorbed solution theory -/

open MeasureTheory
open Domains.Chemistry.Adsorption.ReducedSpreadingPressure
open scoped BigOperators

namespace WantedExt.Chemistry

/-- At one fixed temperature and for one adsorbent, let `q₀ i` be the pure-component fugacity
isotherms of `n ≥ 2` components, with all loadings on a common molar basis. Conditional on an
equilibrium solution with positive bulk fugacities `f`, positive reference fugacities `P₀`,
and adsorbed fractions `0 < x i ≤ 1`, assume `f i = P₀ i * x i`, equal reduced spreading
pressures, and `∑ i, x i = 1`. Each reference point has positive pure loading, nonnegative
loading on `(0, P₀ i]`, and an integrable loading-to-fugacity ratio on `0..P₀ i`.

IAST assigns positive total and component loadings satisfying
`1 / qₜ = ∑ i, x i / q₀ i (P₀ i)` and `q i = x i * qₜ`. The component loadings sum to `qₜ`,
and their mole fractions, computed by `Chemistry.Amounts.moleFraction`, are `x`.
Existence or uniqueness of the equilibrium solution is not asserted.

Physical applicability assumes equally accessible adsorption sites, an ideal adsorbed mixture,
and unchanged guest occupied areas between mixture and pure states, giving the additive
inverse-loading rule. Clustering, hydrogen bonding, or preferential siting can invalidate these
assumptions. These physical conditions are scope qualifications, not a microscopic model.
Pressure replaces fugacity only for an ideal-gas bulk.

Sources: R. Krishna and J. M. van Baten, "How Reliable Is the Ideal Adsorbed Solution Theory for
the Estimation of Mixture Separation Selectivities in Microporous Crystalline Adsorbents?",
*ACS Omega* 6 (2021), 15499–15513, Section 2.1, Eqs. (2)–(5) and (7),
https://doi.org/10.1021/acsomega.1c02136; C. M. Simon, B. Smit and M. Haranczyk,
*pyIAST documentation*, "Theory", "Competitive Langmuir adsorption", and "ModelIsotherm"
(`spreading_pressure`), https://pyiast.readthedocs.io/en/latest/. -/
public theorem_wanted ideal_adsorbed_solution_theory (n : ℕ) (hn : 2 ≤ n)
    (q₀ : Fin n → ℝ → ℝ) (f x P₀ : Fin n → ℝ)
    (hf : ∀ i, 0 < f i) (hP₀ : ∀ i, 0 < P₀ i)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1)
    (hq₀ : ∀ i, 0 < q₀ i (P₀ i))
    (hq_nonneg : ∀ i, ∀ p ∈ Set.Ioc 0 (P₀ i), 0 ≤ q₀ i p)
    (h_integrable : ∀ i, IntervalIntegrable (fun p => q₀ i p / p) volume 0 (P₀ i))
    (h_raoult : ∀ i, f i = P₀ i * x i)
    (h_spreading : ∀ i j,
      reducedSpreadingPressure (q₀ i) (P₀ i) = reducedSpreadingPressure (q₀ j) (P₀ j))
    (h_sum : ∑ i, x i = 1) :
    ∃ (qₜ : ℝ) (q : Fin n → ℝ),
      0 < qₜ ∧ (∀ i, 0 < q i) ∧
      1 / qₜ = ∑ i, x i / q₀ i (P₀ i) ∧
      (∀ i, q i = x i * qₜ) ∧
      (∑ i, q i) = qₜ ∧
      (∀ i, Chemistry.Amounts.moleFraction q i = x i)

end WantedExt.Chemistry
