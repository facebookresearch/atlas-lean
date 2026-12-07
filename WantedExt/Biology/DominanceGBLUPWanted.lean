/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.Data.Matrix.Mul

/-! # Additive–dominance confounding in the DGBLUP marker model -/

@[expose] public section

namespace WantedExt.Biology.DominanceGBLUPWanted

open Matrix

/-- **Confounding of additive and dominance marker effects with two genotype classes.**
For uncentered allele counts `X` and heterozygosity indicators `Z`, if each marker has at
most two of the genotype classes `0`, `1`, `2`, each column of `Z` is affine in the
corresponding column of `X`. Thus `Z = X A + 1 cᵀ` with diagonal `A`, and every dominance
marker effect can be absorbed into additive marker effects and the intercept in `Q`.
Consequently, the map from fixed, additive and dominance coefficients to fitted genotype
means is not injective. The positive marker count ensures a nontrivial dominance coefficient
space; finitely many individuals and markers are represented by `Fin n` and `Fin m`.
This concerns marker coefficients in the DGBLUP marker formulation, not identifiability
of covariance parameters.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1)
(2020), 215–230, https://doi.org/10.1534/genetics.120.303025. -/
public theorem_wanted not_injective_of_two_genotype_classes
    {n m p : ℕ} (hm : 0 < m)
    (X Z : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ)
    (intercept : Fin p) (hintercept : ∀ i, Q i intercept = 1)
    (hclasses : ∀ j, ∃ r s : Fin 3, r ≠ s ∧
      ∀ i, X i j = (r.val : ℝ) ∨ X i j = (s.val : ℝ))
    (hheterozygosity : ∀ i j, Z i j = if X i j = 1 then 1 else 0) :
    ∃ a c : Fin m → ℝ,
      (∀ i j, Z i j = a j * X i j + c j) ∧
      Z = X * diagonal a + vecMulVec (fun _ => 1) c ∧
      (∀ γ : Fin m → ℝ,
        Z *ᵥ γ = X *ᵥ (diagonal a *ᵥ γ) + (fun _ => dotProduct c γ)) ∧
      (∀ (δ : Fin p → ℝ) (β γ : Fin m → ℝ),
        Q *ᵥ δ + X *ᵥ β + Z *ᵥ γ =
          Q *ᵥ (δ + dotProduct c γ • Pi.single intercept 1) +
            X *ᵥ (β + diagonal a *ᵥ γ)) ∧
      ¬ Function.Injective
        (fun θ : (Fin p → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) =>
          Q *ᵥ θ.1 + X *ᵥ θ.2.1 + Z *ᵥ θ.2.2)

end WantedExt.Biology.DominanceGBLUPWanted
