/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz

/-! # Coordinate projection matroid certificate of generic identifiability -/

@[expose] public section

namespace WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted

open scoped BigOperators

/-- The probability simplex in `r + 1` real coordinates. -/
def probabilitySimplex (r : ℕ) : Set (Fin (r + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The algebraic dimension of a model, computed from the coordinate ring of its
Zariski closure. The empty model has dimension `⊥`. -/
noncomputable def algebraicDimension {r : ℕ} (M : Set (Fin (r + 1) → ℝ)) :
    WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin (r + 1)) ℝ ⧸ MvPolynomial.vanishingIdeal ℝ M)

/-- Independence of coordinates `S` in the coordinate projection matroid of the
Zariski closure of `M`: their classes in its coordinate ring are algebraically
independent. Equivalently, no nonzero polynomial in these coordinates vanishes
on `M`, so the coordinate projection has Zariski-dense image. -/
def coordinateIndependent {r : ℕ} (M : Set (Fin (r + 1) → ℝ))
    (S : Set (Fin (r + 1))) : Prop :=
  AlgebraicIndepOn ℝ
    (fun i => Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℝ M) (MvPolynomial.X i)) S

/-- **Coordinate projection matroid certificate of generic identifiability.**
Let `M₁` and `M₂` be subsets of the probability simplex in `r + 1` real coordinates
whose ideals of vanishing real polynomials are prime (irreducible Zariski closures),
with `algebraicDimension M₂ ≤ algebraicDimension M₁`. If a set `S` of coordinates is
independent for `M₂` and not independent for `M₁` (`coordinateIndependent`), then
`algebraicDimension (M₁ ∩ M₂) < min (algebraicDimension M₁) (algebraicDimension M₂)`;
dimension `⊥` covers an empty intersection.

Source: B. Hollering and S. Sullivant, "Identifiability in phylogenetics using
algebraic matroids" (2019), Proposition 3.1, with Definition 2.5 and Proposition
2.6, https://doi.org/10.48550/arXiv.1909.13754. The source states it for irreducible
algebraic models, the images of rational maps into the probability simplex
(Section 2.1), with vanishing ideals of complex polynomials. -/
theorem_wanted identifiable_of_coordinate_independence_difference {r : ℕ}
    (M₁ M₂ : Set (Fin (r + 1) → ℝ))
    (hM₁_simplex : M₁ ⊆ probabilitySimplex r)
    (hM₂_simplex : M₂ ⊆ probabilitySimplex r)
    (hM₁_irreducible : (MvPolynomial.vanishingIdeal ℝ M₁).IsPrime)
    (hM₂_irreducible : (MvPolynomial.vanishingIdeal ℝ M₂).IsPrime)
    (h_dimension : algebraicDimension M₂ ≤ algebraicDimension M₁)
    (S : Set (Fin (r + 1)))
    (h_independent : coordinateIndependent M₂ S)
    (h_dependent : ¬ coordinateIndependent M₁ S) :
    algebraicDimension (M₁ ∩ M₂) < min (algebraicDimension M₁) (algebraicDimension M₂)

end WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted
