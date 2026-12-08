/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Additive–dominance confounding in the DGBLUP marker model

For uncentered allele counts `X` and heterozygosity indicators `Z`, if each marker has at
most two of the genotype classes `0`, `1`, `2`, each column of `Z` is affine in the
corresponding column of `X`. This file proves `not_injective_of_two_genotype_classes`: from
the per-marker affine fit it derives the matrix decomposition `Z = X A + 1 cᵀ` with diagonal
`A`, shows every dominance marker effect is absorbed into additive marker effects and the
intercept in `Q`, and concludes the map from fixed, additive and dominance coefficients to
fitted genotype means is not injective.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1)
(2020), 215–230, https://doi.org/10.1534/genetics.120.303025.
-/

@[expose] public section

namespace Domains.Biology.DominanceGBLUP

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
public theorem not_injective_of_two_genotype_classes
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
    := by
  have hcol : ∀ j, ∃ a c : ℝ, ∀ i, Z i j = a * X i j + c := by
    intro j
    obtain ⟨r, s, hrs, h⟩ := hclasses j
    have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by
      have h3 := r.2
      omega
    have hs : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 := by
      have h3 := s.2
      omega
    rcases hr with hr | hr | hr <;> rcases hs with hs | hs | hs <;> rw [hr, hs] at h
    · exact absurd (Fin.ext_iff.mpr (by omega)) hrs
    · exact ⟨1, 0, fun i => by rcases h i with h' | h' <;> rw [hheterozygosity, h'] <;> norm_num⟩
    · exact ⟨0, 0, fun i => by rcases h i with h' | h' <;> rw [hheterozygosity, h'] <;> norm_num⟩
    · exact ⟨1, 0, fun i => by rcases h i with h' | h' <;> rw [hheterozygosity, h'] <;> norm_num⟩
    · exact absurd (Fin.ext_iff.mpr (by omega)) hrs
    · exact ⟨-1, 2, fun i => by rcases h i with h' | h' <;> rw [hheterozygosity, h'] <;> norm_num⟩
    · exact ⟨0, 0, fun i => by rcases h i with h' | h' <;> rw [hheterozygosity, h'] <;> norm_num⟩
    · exact ⟨-1, 2, fun i => by rcases h i with h' | h' <;> rw [hheterozygosity, h'] <;> norm_num⟩
    · exact absurd (Fin.ext_iff.mpr (by omega)) hrs
  choose a c hac using hcol
  have hmat : Z = X * diagonal a + vecMulVec (fun _ => 1) c := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.vecMulVec_apply, hac j i]
    ring
  have hvec : ∀ γ : Fin m → ℝ,
      Z *ᵥ γ = X *ᵥ (diagonal a *ᵥ γ) + fun _ => dotProduct c γ := by
    intro γ
    ext i
    simp only [Matrix.mulVec, Pi.add_apply]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hac j i]
    ring
  have habsorb : ∀ (δ : Fin p → ℝ) (β γ : Fin m → ℝ),
      Q *ᵥ δ + X *ᵥ β + Z *ᵥ γ =
        Q *ᵥ (δ + dotProduct c γ • Pi.single intercept 1) +
          X *ᵥ (β + diagonal a *ᵥ γ) := by
    intro δ β γ
    have hQ : Q *ᵥ (dotProduct c γ • Pi.single intercept 1) = fun _ => dotProduct c γ := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
      ext i
      simp [Matrix.col_apply, hintercept i]
    rw [hvec γ, Matrix.mulVec_add, Matrix.mulVec_add, hQ]
    abel
  have hnotinj : ¬ Function.Injective
      (fun θ : (Fin p → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) =>
        Q *ᵥ θ.1 + X *ᵥ θ.2.1 + Z *ᵥ θ.2.2) := by
    refine fun hinj => ?_
    have hγ : (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) ≠ 0 := by
      intro hcon
      have h1 := congrFun hcon (⟨0, hm⟩ : Fin m)
      simp [Pi.single_eq_same] at h1
    have heq : (fun θ : (Fin p → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) =>
          Q *ᵥ θ.1 + X *ᵥ θ.2.1 + Z *ᵥ θ.2.2)
          (0, 0, Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) =
        (fun θ : (Fin p → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) =>
          Q *ᵥ θ.1 + X *ᵥ θ.2.1 + Z *ᵥ θ.2.2)
          (dotProduct c (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) • Pi.single intercept 1,
            diagonal a *ᵥ Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ), 0) := by
      simpa [Matrix.mulVec_zero] using habsorb 0 0 (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ))
    have h3 := congrArg (fun θ : (Fin p → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) => θ.2.2)
      (hinj heq)
    dsimp only at h3
    exact hγ h3
  exact ⟨a, c, fun i j => hac j i, hmat, hvec, habsorb, hnotinj⟩

end Domains.Biology.DominanceGBLUP
