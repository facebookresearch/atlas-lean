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
  concentration vanishes for every mass, so no mass satisfies the constraint.

The page states a unique mass `μ₁(λ) > 0` for small `λ > 0`, without specifying the class of the
stationary solutions or the range of the masses. The uniqueness of the mass is local: the proof that
settles the statement (the implicit function theorem at `(λ, μ₁) = (0, 0)`, Theorem 2 of Atsou,
Anjuère, Braud and Goudon (2020)) gives the existence and uniqueness of `μ₁(λ)` only in a
neighbourhood `(0, ε)` of zero, and global uniqueness fails in general (the page-problem issue
#42718 has an example in which two masses give the same small `λ`). The statements are therefore
for the weak solutions in `H¹₀(Ω)` and the masses in `(0, ε)`; the chemoattractant gradient `∇Φ` is
assumed bounded (the sources do not assume it; it holds for regular domains and sources by elliptic
regularity), so that the drift term is a bounded perturbation. The theorem of another paper for
classical fields, with a different source term, is `WantedExt.Biology.SmallTumourEquilibriumWanted`.

## References

* K. Atsou, S. Khou, F. Anjuère, V. M. Braud and T. Goudon, *Analysis of the equilibrium phase in
  immune-controlled tumors provides hints for designing better strategies for cancer treatment*,
  Frontiers in Oncology 12 (2022), 878827, <https://doi.org/10.3389/fonc.2022.878827>: Theorem 2.1,
  which states the unique mass without proof.
* K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, *A size and space structured model describing
  interactions of tumor cells with immune cells reveals cancer persistent equilibrium states in
  tumorigenesis*, Journal of Theoretical Biology 490 (2020), 110163,
  <https://doi.org/10.1016/j.jtbi.2020.110163>: Theorem 2, whose proof (the implicit function
  theorem) gives the local statement; there the source of the immune cells has the form `g(μ₁) p_S`
  in place of `μ₁ R` and `σ`, `p_S` are assumed in `L²`.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ImmuneControlledTumourEquilibriumWanted

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium

/-- **Existence and local uniqueness of the equilibrium mass.** For admissible data and a
chemoattractant `Φ` with bounded gradient there are `ε > 0` and `λ₀ > 0` such that for every mass
`μ ∈ (0, ε)` the stationary immune problem has exactly one solution `C_μ` (up to almost everywhere
equality), and for every death rate `λ ∈ (0, λ₀)` there is exactly one mass `μ₁(λ) ∈ (0, ε)` whose
solution satisfies the constraint `∫_Ω δ C_μ = λ`. The uniqueness is among the masses in `(0, ε)`
only: the proof, by the implicit function theorem at `(λ, μ₁) = (0, 0)`, gives nothing more, and the
mass is not unique among all the masses in general (see the page-problem issue #42718).

Source: Atsou–Anjuère–Braud–Goudon (2020), Theorem 2 (the local statement, with its source term
`g(μ₁) p_S` in place of `μ₁ R`), for the data of Atsou–Khou–Anjuère–Braud–Goudon (2022),
Theorem 2.1, which states the mass as unique without proof. -/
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
then for every mass `μ` every stationary solution vanishes almost everywhere, so its death rate
`∫_Ω δ C` is `0` and the constraint `∫_Ω δ C = λ` fails for `λ > 0`. (Writing the solution as
`C = e^{μ χ Φ / D} w` turns the problem into a coercive symmetric one for `w`, which has only the
zero solution.) If the weight `δ` vanishes almost everywhere the death rate is `0` for every
concentration: `Model.killRate_eq_zero_of_delta_ae_zero`.

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), Theorem 2.1 (the nondegeneracy that its proof
needs). -/
theorem_wanted stationarySolution_eq_zero_of_source_zero {n : ℕ} (m : Model n)
    (hm : m.Setting) (hR : ∀ᵐ x ∂volume.restrict m.Ω, m.R x = 0)
    {Φ : E n → ℝ} {DΦ : Fin n → E n → ℝ} (hΦ : m.IsPotential Φ DΦ)
    (hb : ∃ M : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict m.Ω, |DΦ i x| ≤ M) :
    ∀ μ : ℝ, ∀ C : E n → ℝ, m.IsStationarySolution DΦ μ C → C =ᵐ[volume.restrict m.Ω] 0

end WantedExt.Biology.CancerGenomics.ImmuneControlledTumourEquilibriumWanted
