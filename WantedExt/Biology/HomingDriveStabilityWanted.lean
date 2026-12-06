/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HomingDrive
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Stability of a resident homing drive against resistant alleles
-/

@[expose] public section

namespace WantedExt.Biology.HomingDriveStabilityWanted

open Domains.Biology.PopulationGenetics.HomingDrive
open scoped BigOperators

/-- The non-drive alleles for `n + 1` guides: `inl i` is `Sᵢ`, including `S₀ = W`,
and `inr i` is `Rᵢ₊₁`. -/
abbrev NonDriveAllele (n : ℕ) := Fin (n + 2) ⊕ Fin (n + 1)

/-- `none` is the drive; `some a` is a non-drive allele. -/
abbrev Allele (n : ℕ) := Option (NonDriveAllele n)

/-- The number of destroyed guide targets in a non-drive allele. -/
def destroyedSites {n : ℕ} : NonDriveAllele n → ℕ
  | .inl i => i.val
  | .inr i => i.val + 1

/-- Strict local exponential stability of a monomorphic resident in the genotype simplex,
measured along solutions of the Noble et al. vector field. -/
def IsResidentStable {α : Type*} [Fintype α] [DecidableEq α]
    (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (D : α) : Prop :=
  ∃ r > 0, ∃ C > 0, ∃ c > 0, ∀ (T : ℝ) (x : ℝ → Sym2 α → ℝ),
    0 ≤ T →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f p (x t)) t) →
    (∀ g, 0 ≤ x 0 g) → (∑ g, x 0 g) = 1 → ‖x 0 - driveFree D‖ < r →
    ∀ t ∈ Set.Icc 0 T,
      ‖x t - driveFree D‖ ≤ C * ‖x 0 - driveFree D‖ * Real.exp (-(c * t))

/-- Invasion of a resident by `A`: every sufficiently close population producing `A` gametes
at positive rate has a population trajectory leaving a fixed neighbourhood of the resident. -/
def InvadesResident {α : Type*} [Fintype α] [DecidableEq α]
    (f : Sym2 α → ℝ) (p : Sym2 α → α → ℝ) (D A : α) : Prop :=
  ∃ r > 0, ∀ x₀ : Sym2 α → ℝ,
    (∀ g, 0 ≤ x₀ g) → (∑ g, x₀ g) = 1 → ‖x₀ - driveFree D‖ < r →
    0 < gameteRate f p x₀ A →
    ∃ T > 0, ∃ x : ℝ → Sym2 α → ℝ, x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt x (field f p (x t)) t ∧ (∀ g, 0 ≤ x t g) ∧ (∑ g, x t g) = 1) ∧
      r < ‖x T - driveFree D‖

/-- **Evolutionary stability of a resident homing drive against resistance.** For `n + 1`
guide RNAs, the alleles are `D = none`, `Sᵢ = some (inl i)` for `0 ≤ i ≤ n + 1`, and
`Rᵢ₊₁ = some (inr i)` for `0 ≤ i ≤ n`. Thus `S₀ = W`, and `Sₙ₊₁`, `Rₙ₊₁` are fully
resistant. The `S` alleles retain wild-type function; the `R` alleles carry a resistance cost.
Viabilities are positive and gamete-production probabilities are nonnegative and normalized.
Genotypes without the drive and `DD` segregate normally, as do the fully resistant drive
heterozygotes.

The source's irreversible target-destruction model is made explicit in `hmutation`: a drive
heterozygote may transmit the same non-drive allele or produce one with more destroyed sites,
but cannot create a different non-drive allele with the same or fewer destroyed sites.
Transmission to more resistant alleles is otherwise unrestricted.

The all-`DD` state is an equilibrium and is strictly locally exponentially stable against every
non-drive allele exactly when `max_A (2 p_{DA,A} f_{DA}) < f_{DD}`. Stability is stated through
solutions of the existing genotype dynamics, independently of the displayed threshold.

For the cost-free fully resistant allele `Sₙ₊₁`, normal segregation gives
`2 p_{DSₙ₊₁,Sₙ₊₁} f_{DSₙ₊₁} = f_{DSₙ₊₁}`. If this viability is at least `f_{DD}`, strict
stability fails. A strict fitness advantage gives invasion from nearby population states
producing this allele at positive gamete rate. Equality excludes strict stability but does not
assert invasion. In particular this applies when `f_{DSₙ₊₁} = f_{DW} > f_{DD}`.

Source: C. Noble, J. Olejarz, K. M. Esvelt, G. M. Church and M. A. Nowak,
"Evolutionary dynamics of CRISPR gene drives", Science Advances 3 (2017), e1601964,
Results Eq. (2) and its discussion; Supplementary sections S4 and S7.2.
https://doi.org/10.1126/sciadv.1601964 -/
theorem_wanted resident_stability_iff {n : ℕ}
    (f : Sym2 (Allele n) → ℝ) (p : Sym2 (Allele n) → Allele n → ℝ)
    (hf : ∀ g, 0 < f g) (hp0 : ∀ g a, 0 ≤ p g a)
    (hp1 : ∀ g, ∑ a, p g a = 1)
    (hmendel : ∀ g, none ∉ g ∨ g = s(none, none) → ∀ a, p g a = mendelian g a)
    (hmutation : ∀ a b : NonDriveAllele n,
      b ≠ a → destroyedSites b ≤ destroyedSites a → p s(none, some a) (some b) = 0)
    (hS : p s(none, some (.inl (Fin.last (n + 1))))
      (some (.inl (Fin.last (n + 1)))) = 1 / 2)
    (hR : p s(none, some (.inr (Fin.last n))) (some (.inr (Fin.last n))) = 1 / 2) :
    let D : Allele n := none
    let Sfull : Allele n := some (.inl (Fin.last (n + 1)))
    field f p (driveFree D) = 0 ∧
    (IsResidentStable f p D ↔
      (Finset.univ : Finset (NonDriveAllele n)).sup' Finset.univ_nonempty
        (fun a => 2 * p s(D, some a) (some a) * f s(D, some a)) < f s(D, D)) ∧
    (f s(D, D) ≤ f s(D, Sfull) →
      2 * p s(D, Sfull) Sfull * f s(D, Sfull) = f s(D, Sfull) ∧
      f s(D, D) ≤ 2 * p s(D, Sfull) Sfull * f s(D, Sfull) ∧
      ¬ IsResidentStable f p D ∧
      (f s(D, D) < f s(D, Sfull) → InvadesResident f p D Sfull))

end WantedExt.Biology.HomingDriveStabilityWanted
