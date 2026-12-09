/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted

open scoped BigOperators

/-- Log-concentration coordinates `xᵢ = log (cᵢ / cσ)` of a concentration profile `c` relative to
the standard concentration `cσ`. -/
noncomputable def logConcentrationProfile {m : ℕ} (cσ : ℝ) (c : Fin m → ℝ) : Fin m → ℝ :=
  fun i => Real.log (c i / cσ)

/-- The dimensionless driving force `Θₗ(x) = -(ΔG0 l / RT + ∑ i, n i l * x i)` of reaction `l`
at the log-concentration profile `x`, where `n i l` is the net amount of metabolite `i` made by
reaction `l`, `ΔG0 l` is the standard reaction Gibbs energy of reaction `l`, taken relative to the
standard concentration used for `x`, and `RT` is the gas constant times the temperature. -/
noncomputable def drivingForce {m r : ℕ} (n : Fin m → Fin r → ℝ)
    (ΔG0 : Fin r → ℝ) (RT : ℝ) (x : Fin m → ℝ) (l : Fin r) : ℝ :=
  -(ΔG0 l / RT + ∑ i, n i l * x i)

/-- Log profiles of positive concentrations within the physiological bounds at which every
reaction `l` runs down its Gibbs-energy gradient in the direction of its flux,
`0 < drivingForce n ΔG0 RT x l * v l` (so the set is empty when some `v l = 0`). The standard
concentration `cσ` is the one used to define `ΔG0`. -/
def metabolitePolytope {m r : ℕ} (n : Fin m → Fin r → ℝ) (ΔG0 v : Fin r → ℝ)
    (RT cσ : ℝ) (xmin xmax : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | (∃ c : Fin m → ℝ, (∀ i, 0 < c i) ∧ x = logConcentrationProfile cσ c) ∧
    (∀ i, xmin i ≤ x i ∧ x i ≤ xmax i) ∧
    ∀ l, 0 < drivingForce n ΔG0 RT x l * v l}

/-- The burden-weighted total amount `∑ l, burden l * E l` of an enzyme profile `E`. -/
noncomputable def enzymeCost {r : ℕ} (burden E : Fin r → ℝ) : ℝ :=
  ∑ l, burden l * E l

/-- **Metabolite polytope and enzyme cost function.** For finitely many metabolites and
reactions with real stoichiometry, positive active forward fluxes, positive `RT`, and ordered
physiological bounds, the feasible log profiles are exactly the bounded profiles with
`Θₗ(x) vₗ > 0`, equivalently `Θₗ(x) > 0`. Log coordinates are `log (cᵢ / cσ)` for positive
concentrations and a positive standard concentration `cσ`, using the same convention for `ΔG0`.

For positive forward catalytic constants and enzyme burdens, and kinetic factors in `(0, 1]`
on the polytope, each feasible profile has unique positive enzyme demands solving the separable
rate laws with reversibility factor `1 - exp (-Θₗ(x))`. These demands equal the flux divided by
the catalytic constant and both rate factors. Their burden-weighted sum is the enzyme cost
function on the polytope and has the stated sum-of-quotients formula. The polytope may be empty.

Source: E. Noor, A. Flamholz, A. Bar-Even, D. Davidi, R. Milo and W. Liebermeister,
"The protein cost of metabolic fluxes: prediction from enzymatic rate laws and cost
minimization", PLOS Computational Biology 12 (2016), e1005167,
https://doi.org/10.1371/journal.pcbi.1005167, published open-access version (PMC5094713):
Results, "Enzyme cost as a function of metabolite profiles", Eqs. (3)–(6) and Table 1;
Materials and Methods, "Metabolite polytope and enzyme cost functions". -/
public theorem_wanted polytope_and_enzymeCost (m r : ℕ) (n : Fin m → Fin r → ℝ)
    (ΔG0 v : Fin r → ℝ) (RT cσ : ℝ) (xmin xmax : Fin m → ℝ)
    (hv : ∀ l, 0 < v l) (hRT : 0 < RT) (hcσ : 0 < cσ)
    (hbounds : ∀ i, xmin i ≤ xmax i) (kcat burden : Fin r → ℝ)
    (hkcat : ∀ l, 0 < kcat l) (hburden : ∀ l, 0 < burden l)
    (ηkin : (Fin m → ℝ) → Fin r → ℝ)
    (hηkin : ∀ x ∈ metabolitePolytope n ΔG0 v RT cσ xmin xmax,
      ∀ l, 0 < ηkin x l ∧ ηkin x l ≤ 1) :
    (∀ x, x ∈ metabolitePolytope n ΔG0 v RT cσ xmin xmax ↔
      (∀ i, xmin i ≤ x i ∧ x i ≤ xmax i) ∧
        ∀ l, 0 < drivingForce n ΔG0 RT x l * v l) ∧
    (∀ x, x ∈ metabolitePolytope n ΔG0 v RT cσ xmin xmax ↔
      (∀ i, xmin i ≤ x i ∧ x i ≤ xmax i) ∧
        ∀ l, 0 < drivingForce n ΔG0 RT x l) ∧
    ∃ E : metabolitePolytope n ΔG0 v RT cσ xmin xmax → Fin r → ℝ,
      (∀ x l, 0 < E x l ∧
        v l = E x l * kcat l * (1 - Real.exp (-drivingForce n ΔG0 RT x.val l)) *
          ηkin x.val l ∧
        E x l = v l /
          (kcat l * (1 - Real.exp (-drivingForce n ΔG0 RT x.val l)) * ηkin x.val l)) ∧
      (∀ x (E' : Fin r → ℝ),
        (∀ l, v l = E' l * kcat l * (1 - Real.exp (-drivingForce n ΔG0 RT x.val l)) *
          ηkin x.val l) → E' = E x) ∧
      ∀ x, enzymeCost burden (E x) =
        ∑ l, burden l * (v l /
          (kcat l * (1 - Real.exp (-drivingForce n ΔG0 RT x.val l)) * ηkin x.val l))

end WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted
