/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CoordinateProjectionMatroidIdentifiability

/-!
# Tests for the coordinate projection matroid certificate

`DomainsTest.Biology.CoordinateProjectionMatroidIdentifiability.separating_points` yields
points separating the two models. Tests derive this consequence for equal positive dimensions
with a nonempty intersection, for strictly ordered dimensions, and for disjoint models of
positive dimension.

Source: B. Hollering and S. Sullivant, "Identifiability in phylogenetics using
algebraic matroids" (2019), Proposition 3.1, with Definition 2.5 and Proposition
2.6, https://doi.org/10.48550/arXiv.1909.13754.
-/

@[expose] public section

namespace DomainsTest.Biology.CoordinateProjectionMatroidIdentifiability

open WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted

private theorem separating_points {r : ℕ} (M₁ M₂ : Set (Fin (r + 1) → ℝ))
    (h_dimension : algebraicDimension M₂ ≤ algebraicDimension M₁)
    (h_certificate : algebraicDimension (M₁ ∩ M₂) <
      min (algebraicDimension M₁) (algebraicDimension M₂)) :
    (∃ x ∈ M₁, x ∉ M₂) ∧ (∃ x ∈ M₂, x ∉ M₁) := by
  rw [min_eq_right h_dimension] at h_certificate
  have h₁ : ¬ M₁ ⊆ M₂ := by
    intro h
    rw [Set.inter_eq_left.mpr h] at h_certificate
    exact (not_lt_of_ge h_dimension) h_certificate
  have h₂ : ¬ M₂ ⊆ M₁ := by
    intro h
    rw [Set.inter_eq_right.mpr h] at h_certificate
    exact (lt_irrefl _) h_certificate
  exact ⟨Set.not_subset.mp h₁, Set.not_subset.mp h₂⟩

example {r : ℕ} (M₁ M₂ : Set (Fin (r + 1) → ℝ))
    (hM₁_simplex : M₁ ⊆ probabilitySimplex r)
    (hM₂_simplex : M₂ ⊆ probabilitySimplex r)
    (hM₁_irreducible : (MvPolynomial.vanishingIdeal ℝ M₁).IsPrime)
    (hM₂_irreducible : (MvPolynomial.vanishingIdeal ℝ M₂).IsPrime)
    (d : ℕ) (hd : 0 < d)
    (h₁ : algebraicDimension M₁ = d) (h₂ : algebraicDimension M₂ = d)
    (h_intersection : (M₁ ∩ M₂).Nonempty)
    (S : Set (Fin (r + 1))) (hi : coordinateIndependent M₂ S)
    (hn : ¬ coordinateIndependent M₁ S) :
    0 < algebraicDimension M₂ ∧ algebraicDimension (M₁ ∩ M₂) < d ∧
      ∃ z ∈ M₁ ∩ M₂, (∃ x ∈ M₁, x ∉ M₂) ∧ (∃ x ∈ M₂, x ∉ M₁) := by
  have h_dimension : algebraicDimension M₂ ≤ algebraicDimension M₁ := by rw [h₁, h₂]
  have hc := identifiable_of_coordinate_independence_difference M₁ M₂
    hM₁_simplex hM₂_simplex hM₁_irreducible hM₂_irreducible h_dimension S hi hn
  obtain ⟨z, hz⟩ := h_intersection
  refine ⟨?_, ?_, z, hz, separating_points M₁ M₂ h_dimension hc⟩
  · rw [h₂]
    exact_mod_cast hd
  · simpa [h₁, h₂] using hc

example {r : ℕ} (M₁ M₂ : Set (Fin (r + 1) → ℝ))
    (hM₁_simplex : M₁ ⊆ probabilitySimplex r)
    (hM₂_simplex : M₂ ⊆ probabilitySimplex r)
    (hM₁_irreducible : (MvPolynomial.vanishingIdeal ℝ M₁).IsPrime)
    (hM₂_irreducible : (MvPolynomial.vanishingIdeal ℝ M₂).IsPrime)
    (h_dimension : algebraicDimension M₂ < algebraicDimension M₁)
    (S : Set (Fin (r + 1))) (hi : coordinateIndependent M₂ S)
    (hn : ¬ coordinateIndependent M₁ S) :
    (∃ x ∈ M₁, x ∉ M₂) ∧ (∃ x ∈ M₂, x ∉ M₁) := by
  exact separating_points M₁ M₂ h_dimension.le
    (identifiable_of_coordinate_independence_difference M₁ M₂ hM₁_simplex hM₂_simplex
      hM₁_irreducible hM₂_irreducible h_dimension.le S hi hn)

example {r : ℕ} (M₁ M₂ : Set (Fin (r + 1) → ℝ))
    (hM₁_simplex : M₁ ⊆ probabilitySimplex r)
    (hM₂_simplex : M₂ ⊆ probabilitySimplex r)
    (hM₁_irreducible : (MvPolynomial.vanishingIdeal ℝ M₁).IsPrime)
    (hM₂_irreducible : (MvPolynomial.vanishingIdeal ℝ M₂).IsPrime)
    (h_dimension : algebraicDimension M₂ ≤ algebraicDimension M₁)
    (h_positive : 0 < algebraicDimension M₂) (h_disjoint : M₁ ∩ M₂ = ∅)
    (S : Set (Fin (r + 1))) (hi : coordinateIndependent M₂ S)
    (hn : ¬ coordinateIndependent M₁ S) :
    algebraicDimension (M₁ ∩ M₂) = ⊥ ∧ 0 < algebraicDimension M₁ ∧
      (∃ x ∈ M₁, x ∉ M₂) ∧ (∃ x ∈ M₂, x ∉ M₁) := by
  have hc := identifiable_of_coordinate_independence_difference M₁ M₂
    hM₁_simplex hM₂_simplex hM₁_irreducible hM₂_irreducible h_dimension S hi hn
  refine ⟨?_, h_positive.trans_le h_dimension, separating_points M₁ M₂ h_dimension hc⟩
  rw [h_disjoint, algebraicDimension, MvPolynomial.vanishingIdeal_empty]
  exact ringKrullDim_eq_bot_of_subsingleton

end DomainsTest.Biology.CoordinateProjectionMatroidIdentifiability
