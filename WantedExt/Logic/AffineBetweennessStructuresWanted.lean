/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.AffineBetweenness
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace MathlibExt.Logic.AffineBetweennessStructuresWanted

open AffineBetweenness FirstOrder

/-- Euclidean space of positive dimension `n + 1`. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The predicates and defining properties of affine betweenness geometry in real Euclidean
dimension `n + 1`: for a subset, the data specify its lines, its linearly regular flats and local
linear extension, with their defining equivalences; restricted weak betweenness is the equality
of distances, the unary mark is membership, and the two expansion theories are truth for all
marks and for all finite marks. -/
structure AffineBetweennessData (n : ℕ) where
  /-- Restricted betweenness is the Euclidean distance equality. -/
  between_iff : ∀ (T : Set (Point n)) (P : Set T) (x : Fin 3 → T),
    @Language.Structure.RelMap expansionLanguage T (expansion T P) 3
      ExpansionRelation.between x ↔
        dist (x 0).val (x 2).val = dist (x 0).val (x 1).val + dist (x 1).val (x 2).val
  /-- The unary relation is the chosen subset of the restricted domain. -/
  mark_iff : ∀ (T : Set (Point n)) (P : Set T) (x : Fin 1 → T),
    @Language.Structure.RelMap expansionLanguage T (expansion T P) 1
      ExpansionRelation.mark x ↔ x 0 ∈ P
  /-- The theory of all expansions quantifies over every unary predicate. -/
  unaryTheory_iff : ∀ (T : Set (Point n)) (φ : expansionLanguage.Sentence),
    φ ∈ unaryExpansionTheory T ↔
      ∀ P : Set T, @Language.Sentence.Realize expansionLanguage T (expansion T P) φ
  /-- The finite-predicate theory quantifies over exactly the finite predicates. -/
  finiteTheory_iff : ∀ (T : Set (Point n)) (φ : expansionLanguage.Sentence),
    φ ∈ finiteUnaryExpansionTheory T ↔
      ∀ P : Set T, P.Finite →
        @Language.Sentence.Realize expansionLanguage T (expansion T P) φ
  /-- Lines of a restricted betweenness structure. -/
  isLine : Set (Point n) → Set (Point n) → Prop
  /-- Lines contain two distinct points and satisfy collinearity and betweenness closure. -/
  isLine_iff : ∀ (T L : Set (Point n)),
    isLine T L ↔ L ⊆ T ∧ (∃ s ∈ L, ∃ t ∈ L, s ≠ t) ∧ Collinear ℝ L ∧
      ∀ s ∈ L, ∀ t ∈ L, s ≠ t → ∀ u ∈ T,
        (Wbtw ℝ s u t ∨ Wbtw ℝ s t u) → u ∈ L
  /-- Linearly regular flats of a specified affine dimension. -/
  isRegularFlat : ℕ → Set (Point n) → Prop
  /-- Regular flats are nonempty, have exact affine dimension, and are complete and closed. -/
  isRegularFlat_iff : ∀ (m : ℕ) (U : Set (Point n)),
    isRegularFlat m U ↔ U.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ U).direction = m ∧
      (∀ L : Set (Point n), isLine U L →
        ∀ r ∈ affineSpan ℝ L, ∀ ε : ℝ, 0 < ε → ∃ s ∈ L, dist s r < ε) ∧
      (∀ L₁ L₂ : Set (Point n), isLine U L₁ → isLine U L₂ → L₁ ≠ L₂ →
        ((affineSpan ℝ L₁ : Set (Point n)) ∩
          (affineSpan ℝ L₂ : Set (Point n))).Nonempty →
        ∃ s ∈ U, s ∈ L₁ ∩ L₂)
  /-- Local containment of a linearly regular flat. -/
  extendsLinearly : ℕ → Set (Point n) → Prop
  /-- Linear extension contains a positive-radius neighborhood in a regular flat. -/
  extendsLinearly_iff : ∀ (m : ℕ) (T : Set (Point n)),
    extendsLinearly m T ↔ ∃ S : Set (Point n), isRegularFlat m S ∧
      ∃ x ∈ S ∩ T, ∃ ε : ℝ, 0 < ε ∧ {u ∈ S | dist x u < ε} ⊆ T

/-- **Line, flat and extension predicates for affine betweenness.**
Affine betweenness structures, their unrestricted and finite unary expansion theories,
lines, linearly regular flats, and linear extension, as defined by A. Kuusisto, J. Meyers,
and J. Virtema, *Undecidable First-Order Theories of Affine Geometries*, Section 2.3,
Logical Methods in Computer Science 9(4:26), 2013,
https://doi.org/10.2168/LMCS-9(4:26)2013; https://arxiv.org/abs/1310.8200v3.

The ambient dimension is `n + 1`. Exact affine dimension is the dimension of the affine
span: this expresses containment in an `m`-dimensional affine flat and excludes containing
flats of smaller dimension, including the source's zero-dimensional case. Real extensions
of lines are their affine spans. Intersection closure concerns distinct lines, as in the
source. Unary predicates range over all subsets of `T`, including the empty subset. -/
def_wanted affineBetweennessStructures (n : ℕ) : AffineBetweennessData n

end MathlibExt.Logic.AffineBetweennessStructuresWanted
