/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

/-! # The Shapiro–Shapley convex-optimization uniqueness theorem for chemical equilibrium -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Matrix

/-- The feasible compositions `P = {n ∈ ℝ^m_{≥0} | A n = b}` of a single ideal mixture with
formula matrix `A` (`A k i` atoms of element `k` in species `i`) and elemental amounts `b`. -/
def elementBalanceSet {ℓ m : ℕ} (A : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ) :
    Set (Fin m → ℝ) :=
  {n | (∀ i, 0 ≤ n i) ∧ A *ᵥ n = b}

/-- The dimensionless Gibbs energy of an ideal mixture,
`G(n) = ∑ᵢ nᵢ (gᵢ + ln(nᵢ / N(n)))` with `N(n) = ∑ᵢ nᵢ`, where `gᵢ` are the standard chemical
potentials divided by `RT`. The convention `0 ln 0 = 0` holds because a term with `nᵢ = 0`
vanishes. -/
noncomputable def idealGibbsEnergy {m : ℕ} (g : Fin m → ℝ) (n : Fin m → ℝ) : ℝ :=
  ∑ i, n i * (g i + Real.log (n i / ∑ j, n j))

/-- The species that can occur at all, `I₊ = {i | nᵢ > 0 for some n ∈ P}`. -/
def reachableSpecies {ℓ m : ℕ} (A : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ) : Set (Fin m) :=
  {i | ∃ n ∈ elementBalanceSet A b, 0 < n i}

/-- `n` satisfies the law of mass action for every reaction supported on the reachable species:
for every reaction vector `ν ∈ ker A` with `νᵢ = 0` for `i ∉ I₊`,
`∏ᵢ (nᵢ / N(n))^{νᵢ} = exp(-∑ᵢ νᵢ gᵢ)` (factors with `νᵢ = 0` equal `1`, so the product is over
`I₊`). -/
def SatisfiesMassAction {ℓ m : ℕ} (A : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (g : Fin m → ℝ) (n : Fin m → ℝ) : Prop :=
  ∀ ν : Fin m → ℝ, A *ᵥ ν = 0 → (∀ i, i ∉ reachableSpecies A b → ν i = 0) →
    ∏ i, (n i / ∑ j, n j) ^ ν i = Real.exp (-∑ i, ν i * g i)

/-- **The Shapiro–Shapley theorem.** Let `m, ℓ ≥ 1`, let `A` be an `ℓ × m` formula matrix with
nonnegative entries and no zero column, let `b ∈ ℝ^ℓ` with `b ≠ 0` and nonempty feasible set
`P = {n ≥ 0 | A n = b}`, and let `g ∈ ℝ^m` be dimensionless standard potentials. With
`G(n) = ∑ᵢ nᵢ (gᵢ + ln(nᵢ / N(n)))` and `I₊ = {i | nᵢ > 0 for some n ∈ P}`:

1. `P` is compact and does not contain `0`, and `G` is continuous and strictly convex on `P`;
2. `G` has exactly one minimizer `n*` on `P`, and `n*ᵢ > 0` if and only if `i ∈ I₊`;
3. there are element potentials `λ ∈ ℝ^ℓ` with `gᵢ + ln(n*ᵢ / N(n*)) = ∑ₖ λₖ Aₖᵢ` for every
   `i ∈ I₊`; equivalently, `n*` satisfies the law of mass action
   `∏_{i ∈ I₊} (n*ᵢ / N(n*))^{νᵢ} = exp(-∑_{i ∈ I₊} νᵢ gᵢ)` for every reaction vector
   `ν ∈ ker A` supported on `I₊`;
4. conversely, `n*` is the only `n ∈ P` with `nᵢ > 0` for all `i ∈ I₊` satisfying these
   mass-action laws.

The hypothesis `b ≠ 0` gives strict convexity: `G` is positively homogeneous of degree one, hence
affine along rays, and `A n = b = A (t n)` with `t ≠ 1` would force `b = 0`. With several ideal
phases uniqueness of the phase amounts can fail.

Source: N. Z. Shapiro and L. S. Shapley, *Mass action laws and the Gibbs free energy function*,
Journal of the Society for Industrial and Applied Mathematics 13 (1965), no. 2, 353–375,
https://doi.org/10.1137/0113020. -/
public theorem_wanted shapiroShapley_chemical_equilibrium {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (A : Matrix (Fin ℓ) (Fin m) ℝ) (hA : ∀ k i, 0 ≤ A k i) (hcol : ∀ i, (fun k => A k i) ≠ 0)
    (b : Fin ℓ → ℝ) (hb : b ≠ 0) (hP : (elementBalanceSet A b).Nonempty) (g : Fin m → ℝ) :
    IsCompact (elementBalanceSet A b) ∧ (0 : Fin m → ℝ) ∉ elementBalanceSet A b ∧
    ContinuousOn (idealGibbsEnergy g) (elementBalanceSet A b) ∧
    StrictConvexOn ℝ (elementBalanceSet A b) (idealGibbsEnergy g) ∧
    ∃ nstar ∈ elementBalanceSet A b,
      (∀ n ∈ elementBalanceSet A b, idealGibbsEnergy g nstar ≤ idealGibbsEnergy g n) ∧
      (∀ n ∈ elementBalanceSet A b,
        (∀ n' ∈ elementBalanceSet A b, idealGibbsEnergy g n ≤ idealGibbsEnergy g n') →
          n = nstar) ∧
      (∀ i, 0 < nstar i ↔ i ∈ reachableSpecies A b) ∧
      (∃ lam : Fin ℓ → ℝ, ∀ i ∈ reachableSpecies A b,
        g i + Real.log (nstar i / ∑ j, nstar j) = ∑ k, lam k * A k i) ∧
      SatisfiesMassAction A b g nstar ∧
      ∀ n ∈ elementBalanceSet A b, (∀ i ∈ reachableSpecies A b, 0 < n i) →
        SatisfiesMassAction A b g n → n = nstar

end WantedExt.Chemistry.ThermodynamicsCoagulation
