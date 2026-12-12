/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium

/-!
# Equilibrium phase of an immune-controlled tumour as a constrained eigenproblem

Statements about the stationary immune problem of
`Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium`:

* `exists_unique_equilibriumMass`: for a death rate `λ > 0` small enough there is a unique small
  tumour mass `μ₁(λ) > 0` for which the stationary concentration of the immune cells has the death
  rate `∫_Ω δ C = λ`;
* `stationarySolution_eq_zero_of_source_zero`: without an activation source the stationary
  concentration vanishes, so no mass satisfies the constraint.

The page states the unique mass `μ₁(λ) > 0` without specifying the class of the stationary
solutions or the range of the masses. The statements are for the weak solutions in `H¹₀(Ω)` and the
masses in a neighbourhood `(0, ε)` of zero, in which the stationary problem has exactly one solution
(the case of small tumours of the source); the chemoattractant gradient `∇Φ` is assumed bounded,
which holds for regular domains and sources by elliptic regularity.

## References

* K. Atsou, S. Khou, F. Anjuère, V. M. Braud and T. Goudon, *Analysis of the equilibrium phase in
  immune-controlled tumors provides hints for designing better strategies for cancer treatment*,
  Frontiers in Oncology 12 (2022), 878827, <https://doi.org/10.3389/fonc.2022.878827>: Theorem 2.1,
  whose proof the source refers to the earlier study of the model (Theorem 2 there).
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ImmuneControlledTumourEquilibriumWanted

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium

/-- **Existence and uniqueness of the equilibrium mass.** For admissible data and a chemoattractant
`Φ` with bounded gradient there are `ε > 0` and `λ₀ > 0` such that for every mass `μ ∈ (0, ε)` the
stationary immune problem has exactly one solution `C_μ` (up to almost everywhere equality), and for
every death rate `λ ∈ (0, λ₀)` there is exactly one mass `μ₁(λ) ∈ (0, ε)` whose solution satisfies
the constraint `∫_Ω δ C_μ = λ`.

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), Theorem 2.1. -/
theorem_wanted exists_unique_equilibriumMass {n : ℕ} (m : Model n) (hm : m.Admissible)
    {Φ : E n → ℝ} {DΦ : Fin n → E n → ℝ} (hΦ : m.IsPotential Φ DΦ)
    (hb : ∃ M : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict m.Ω, |DΦ i x| ≤ M) :
    ∃ ε lam₀ : ℝ, 0 < ε ∧ 0 < lam₀ ∧
      (∀ μ ∈ Ioo 0 ε, ∃ C : E n → ℝ, m.IsStationarySolution DΦ μ C ∧
        ∀ C' : E n → ℝ, m.IsStationarySolution DΦ μ C' → C' =ᵐ[volume.restrict m.Ω] C) ∧
      ∀ lam ∈ Ioo 0 lam₀, ∃ μ ∈ Ioo 0 ε,
        (∃ C : E n → ℝ, m.IsStationarySolution DΦ μ C ∧ m.killRate C = lam) ∧
        ∀ μ' ∈ Ioo 0 ε, ∀ C' : E n → ℝ,
          m.IsStationarySolution DΦ μ' C' → m.killRate C' = lam → μ' = μ

/-- **Without a source there is no equilibrium.** For data in the `Model.Setting` and a
chemoattractant `Φ` with bounded gradient, if the activation source `R` vanishes almost everywhere
there is `ε > 0` such that for every mass `μ ∈ (0, ε)` every stationary solution vanishes almost
everywhere, so its death rate `∫_Ω δ C` is `0` and the constraint `∫_Ω δ C = λ` fails for `λ > 0`.
(If the weight `δ` vanishes almost everywhere the death rate is `0` for every concentration:
`Model.killRate_eq_zero_of_delta_ae_zero`.)

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), Theorem 2.1 (the nondegeneracy that its proof
needs). -/
theorem_wanted stationarySolution_eq_zero_of_source_zero {n : ℕ} (m : Model n)
    (hm : m.Setting) (hR : ∀ᵐ x ∂volume.restrict m.Ω, m.R x = 0)
    {Φ : E n → ℝ} {DΦ : Fin n → E n → ℝ} (hΦ : m.IsPotential Φ DΦ)
    (hb : ∃ M : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict m.Ω, |DΦ i x| ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ ∈ Ioo 0 ε, ∀ C : E n → ℝ, m.IsStationarySolution DΦ μ C →
      C =ᵐ[volume.restrict m.Ω] 0

end WantedExt.Biology.CancerGenomics.ImmuneControlledTumourEquilibriumWanted
