/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Metabolite polytope and enzyme cost function

`WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted.logConcentrationProfile` gives logarithmic
concentration coordinates, and
`WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted.drivingForce` gives dimensionless reaction
driving forces. `WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted.metabolitePolytope` imposes
positive concentration representation, physiological bounds and positive driving-force–flux
products. `WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted.enzymeCost` is the
burden-weighted total `∑ l, burden l * E l` of an enzyme profile `E`.

## Main results

`WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted.polytope_and_enzymeCost` characterizes
feasibility for positive forward fluxes and standard concentration, positive `RT` and ordered
bounds. For positive catalytic constants and burdens and kinetic factors in `(0, 1]` on the
polytope, it constructs unique positive enzyme demands satisfying the separable rate laws and
the quotient cost formula. The proof uses exponential concentration profiles, positivity of
reversibility factors, and division by positive rate factors; it allows an empty polytope.
Positive `RT`, ordered bounds and positive burdens are the source's modelling hypotheses,
retained for faithfulness; the conclusion does not depend on them.

Source: E. Noor, A. Flamholz, A. Bar-Even, D. Davidi, R. Milo and W. Liebermeister,
"The protein cost of metabolic fluxes: prediction from enzymatic rate laws and cost
minimization", PLOS Computational Biology 12 (2016), e1005167,
https://doi.org/10.1371/journal.pcbi.1005167, published open-access version (PMC5094713):
Results, "Enzyme cost as a function of metabolite profiles", Eqs. (3)–(6) and Table 1;
Materials and Methods, "Metabolite polytope and enzyme cost functions".
-/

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
public theorem polytope_and_enzymeCost (m r : ℕ) (n : Fin m → Fin r → ℝ)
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
          (kcat l * (1 - Real.exp (-drivingForce n ΔG0 RT x.val l)) * ηkin x.val l)) := by
  have _ := hRT
  have _ := hbounds
  have _ := hburden
  have hproduct : ∀ x, x ∈ metabolitePolytope n ΔG0 v RT cσ xmin xmax ↔
      (∀ i, xmin i ≤ x i ∧ x i ≤ xmax i) ∧
        ∀ l, 0 < drivingForce n ΔG0 RT x l * v l := by
    intro x
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨⟨fun i => cσ * Real.exp (x i), ?_, ?_⟩, hx⟩
      · exact fun i => mul_pos hcσ (Real.exp_pos (x i))
      · funext i
        simp [logConcentrationProfile, mul_div_cancel_left₀, ne_of_gt hcσ]
  have hforce : ∀ x, x ∈ metabolitePolytope n ΔG0 v RT cσ xmin xmax ↔
      (∀ i, xmin i ≤ x i ∧ x i ≤ xmax i) ∧
        ∀ l, 0 < drivingForce n ΔG0 RT x l := by
    intro x
    rw [hproduct x]
    constructor
    · exact fun hx => ⟨hx.1, fun l => (mul_pos_iff_of_pos_right (hv l)).mp (hx.2 l)⟩
    · exact fun hx => ⟨hx.1, fun l => mul_pos (hx.2 l) (hv l)⟩
  refine ⟨hproduct, hforce, ?_⟩
  have hden (x : metabolitePolytope n ΔG0 v RT cσ xmin xmax) (l : Fin r) :
      0 < kcat l * (1 - Real.exp (-drivingForce n ΔG0 RT x.val l)) * ηkin x.val l := by
    have hθ := ((hforce x.val).mp x.property).2 l
    have hrev : 0 < 1 - Real.exp (-drivingForce n ΔG0 RT x.val l) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ))
    exact mul_pos (mul_pos (hkcat l) hrev) (hηkin x.val x.property l).1
  refine ⟨fun x l => v l /
    (kcat l * (1 - Real.exp (-drivingForce n ΔG0 RT x.val l)) * ηkin x.val l),
    ?_, ?_, ?_⟩
  · intro x l
    refine ⟨div_pos (hv l) (hden x l), ?_, rfl⟩
    simpa only [mul_assoc] using (div_mul_cancel₀ (v l) (ne_of_gt (hden x l))).symm
  · intro x E' hE'
    funext l
    apply (eq_div_iff (ne_of_gt (hden x l))).mpr
    simpa only [mul_assoc] using (hE' l).symm
  · intro x
    rfl

end WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted
