/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Probability.Distributions.ChiSquare

/-! # Dominance and interaction logistic models for multi-allelic loci -/

@[expose] public noncomputable section

namespace WantedExt.Biology.DominanceInteractionWanted

open scoped BigOperators ENNReal

/-- Allele dosages between zero and two. -/
abbrev Dosage (m : ℕ) := Fin m → Set.Icc (0 : ℝ) 2

/-- Unordered distinct allele pairs, represented with the smaller index first. -/
abbrev AllelePair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- The dosage-based heterozygosity coding `1 - |1 - x|` of a dosage `x` (1 at dosage 1, 0 at
dosages 0 and 2). -/
def heterozygosity (x : ℝ) : ℝ := 1 - |1 - x|

/-- The additive plus dominance contribution `a * x + d * heterozygosity x` of one allele with
additive coefficient `a`, dominance coefficient `d` and dosage `x`. -/
def alleleContribution (a d x : ℝ) : ℝ := a * x + d * heterozygosity x

/-- Logistic probabilities and a positive-degree chi-square comparison rule.
Indices are zero-based; index `m - 1` is the reference allele. -/
structure LocusModels (m : ℕ) where
  additive : ℝ → (Fin (m - 1) → ℝ) → ℝ → Dosage m → Set.Ioo (0 : ℝ) 1
  dominance : ℝ → (Fin (m - 1) → ℝ) → (Fin m → ℝ) → ℝ →
    Dosage m → Set.Ioo (0 : ℝ) 1
  interaction : ℝ → (Fin (m - 1) → ℝ) → (AllelePair m → ℝ) → ℝ →
    Dosage m → Set.Ioo (0 : ℝ) 1
  calibration : (k : ℕ) → 0 < k → ℝ → ℝ → ℝ≥0∞

/-- The additive, dominance and pairwise-interaction logistic models at a locus
with `m > 0` alleles. The last allele is the reference, leaving `m - 1`
additive coefficients; all models share the intercept `θ` and covariate term `C`.
Dominance uses `1 - |1 - x|`, and interaction uses each distinct pair once.
The heterozygous and homozygous effects are per-allele contributions; a
heterozygote carrying two distinct alleles includes both contributions.

Additive is nested in dominance for all bounded dosages. Dominance is nested
in interaction on diploid hard calls (dosages in `{0, 1, 2}` summing to two),
with pair coefficient `d_j + d_h`. This genotype-domain restriction is explicit:
the displayed dosage bounds alone do not imply dominance-to-interaction nesting.

The comparison rule uses the upper tail of a chi-square reference law at
`-2 (ℓ₀ - ℓ₁)`. Its nominal coefficient-count differences are `m` and
`m (m - 1) / 2 - m`, with subtraction in `ℤ`. Calibration is defined only
for positive degrees of freedom. These are prescribed reference calibrations,
not an exact sampling-distribution assertion or a design-rank assertion.

Source: T. L. Lenz et al., "Widespread non-additive and interaction effects
within HLA loci modulate the risk of autoimmune diseases", Nature Genetics
47 (2015), 1085–1090, Online Methods, Eqs. (1)–(4).
https://doi.org/10.1038/ng.3379 -/
def_wanted dominanceAndInteractionModels (m : ℕ) (hm : 0 < m) :
    {M : LocusModels m //
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (C : ℝ) (x : Dosage m),
        Real.log ((M.additive θ a C x : ℝ) / (1 - M.additive θ a C x)) =
          θ + (∑ j, a j * (x (j.castLE (Nat.sub_le m 1)) : ℝ)) + C) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (d : Fin m → ℝ)
          (C : ℝ) (x : Dosage m),
        Real.log ((M.dominance θ a d C x : ℝ) / (1 - M.dominance θ a d C x)) =
          θ + (∑ j, a j * (x (j.castLE (Nat.sub_le m 1)) : ℝ)) +
            (∑ j, d j * heterozygosity (x j)) + C) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (φ : AllelePair m → ℝ)
          (C : ℝ) (x : Dosage m),
        Real.log ((M.interaction θ a φ C x : ℝ) / (1 - M.interaction θ a φ C x)) =
          θ + (∑ j, a j * (x (j.castLE (Nat.sub_le m 1)) : ℝ)) +
            (∑ p, φ p * (x p.val.1 : ℝ) * (x p.val.2 : ℝ)) + C) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (C : ℝ) (x : Dosage m),
        M.dominance θ a (fun _ => 0) C x = M.additive θ a C x) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (d : Fin m → ℝ)
          (C : ℝ) (x : Dosage m),
        (∀ j, (x j : ℝ) = 0 ∨ (x j : ℝ) = 1 ∨ (x j : ℝ) = 2) →
        (∑ j, (x j : ℝ)) = 2 →
        M.interaction θ a (fun p => d p.val.1 + d p.val.2) C x =
          M.dominance θ a d C x) ∧
      (∀ x : Set.Icc (0 : ℝ) 2, heterozygosity x = 1 ↔ (x : ℝ) = 1) ∧
      (∀ a d : ℝ, alleleContribution a d 1 = a + d ∧
        alleleContribution a d 2 = 2 * a) ∧
      Fintype.card (AllelePair m) = m * (m - 1) / 2 ∧
      ((Fintype.card (Fin (m - 1)) + Fintype.card (Fin m) : ℕ) : ℤ) -
          Fintype.card (Fin (m - 1)) = (m : ℤ) ∧
      ((Fintype.card (Fin (m - 1)) + Fintype.card (AllelePair m) : ℕ) : ℤ) -
          (Fintype.card (Fin (m - 1)) + Fintype.card (Fin m) : ℕ) =
        (m : ℤ) * (m - 1) / 2 - m ∧
      (∀ (k : ℕ) (hk : 0 < k) (ℓ₀ ℓ₁ : ℝ),
        M.calibration k hk ℓ₀ ℓ₁ =
          ProbabilityTheory.chiSquareSurvival k (-2 * (ℓ₀ - ℓ₁)))}

end WantedExt.Biology.DominanceInteractionWanted
