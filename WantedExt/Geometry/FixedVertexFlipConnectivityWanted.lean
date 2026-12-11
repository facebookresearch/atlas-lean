/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.Geometry.FixedVertexFlipConnectivityWanted

/-!
# Fixed-vertex flip connectivity for regular triangulations

Source: L. Pournin and T. M. Liebling, "Constrained paths in the flip-graph of regular
triangulations", Computational Geometry 37 (2007), no. 2, 134-140,
https://doi.org/10.1016/j.comgeo.2006.07.001, Section 2 (definitions) and Section 3
(Theorem 8 and Corollary 9).
-/

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def affDim (d : ℕ) (A : Finset (Point d)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ (A : Set (Point d))).direction

def IsTriangulation (d : ℕ) (T : Finset (Finset (Point d)))
    (A : Finset (Point d)) : Prop :=
  (∀ σ ∈ T, σ ⊆ A ∧ σ.card = affDim d A + 1 ∧
    AffineIndependent ℝ (Subtype.val : ↥(σ : Set (Point d)) → Point d)) ∧
  (⋃ σ ∈ (T : Set (Finset (Point d))), convexHull ℝ (σ : Set (Point d)))
    = convexHull ℝ (A : Set (Point d)) ∧
  ∀ σ ∈ T, ∀ τ ∈ T,
    convexHull ℝ (σ : Set (Point d)) ∩ convexHull ℝ (τ : Set (Point d)) =
      convexHull ℝ ((σ : Set (Point d)) ∩ (τ : Set (Point d)))

def vertexSet (d : ℕ) (T : Finset (Finset (Point d))) : Set (Point d) :=
  { x | ∃ σ ∈ T, x ∈ σ }

def IsLowerCell (d : ℕ) (ω : Point d → ℝ) (A σ : Finset (Point d)) : Prop :=
  σ ⊆ A ∧
  ∃ a : Point d, ∃ b : ℝ,
    (∀ x ∈ A, inner (𝕜 := ℝ) a x + b ≤ ω x) ∧
    ∀ x ∈ A, (inner (𝕜 := ℝ) a x + b = ω x ↔ x ∈ σ)

def IsMaxLowerCell (d : ℕ) (ω : Point d → ℝ) (A σ : Finset (Point d)) : Prop :=
  IsLowerCell d ω A σ ∧
  ∀ τ : Finset (Point d), IsLowerCell d ω A τ → σ ⊆ τ → τ ⊆ σ

def IsRegularTriangulation (d : ℕ) (T : Finset (Finset (Point d)))
    (A : Finset (Point d)) : Prop :=
  IsTriangulation d T A ∧
  ∃ ω : Point d → ℝ, ∀ σ, σ ∈ T ↔ IsMaxLowerCell d ω A σ

def IsCircuit (d : ℕ) (Z : Finset (Point d)) : Prop :=
  ¬ AffineIndependent ℝ (Subtype.val : ↥(Z : Set (Point d)) → Point d) ∧
  ∀ Y : Finset (Point d), Y ⊂ Z →
    AffineIndependent ℝ (Subtype.val : ↥(Y : Set (Point d)) → Point d)

def IsRadonPartition (d : ℕ) (Zplus Zminus : Finset (Point d)) : Prop :=
  Disjoint Zplus Zminus ∧ Zplus.Nonempty ∧ Zminus.Nonempty ∧
  (convexHull ℝ (Zplus : Set (Point d)) ∩
    convexHull ℝ (Zminus : Set (Point d))).Nonempty

open Classical in
def IsGeomFlip (d : ℕ) (T T' : Finset (Finset (Point d)))
    (A : Finset (Point d)) : Prop :=
  ∃ Zplus Zminus : Finset (Point d), ∃ L : Finset (Finset (Point d)),
    Zplus ⊆ A ∧ Zminus ⊆ A ∧
    L.Nonempty ∧
    (∀ l ∈ L, l ⊆ A ∧ Disjoint (Zplus ∪ Zminus) l) ∧
    IsRadonPartition d Zplus Zminus ∧
    IsCircuit d (Zplus ∪ Zminus) ∧
    (∀ σ, (σ ∈ T ∧ σ ∉ T') ↔
      ∃ z ∈ Zminus, ∃ l ∈ L, σ = ((Zplus ∪ Zminus).erase z) ∪ l) ∧
    ∀ σ, (σ ∈ T' ∧ σ ∉ T) ↔
      ∃ z ∈ Zplus, ∃ l ∈ L, σ = ((Zplus ∪ Zminus).erase z) ∪ l

def flipGraph (d : ℕ) (A : Finset (Point d)) :
    SimpleGraph { T : Finset (Finset (Point d)) //
      IsRegularTriangulation d T A ∧ vertexSet d T = ↑A } :=
  SimpleGraph.fromRel (fun T T' => IsGeomFlip d T.val T'.val A)

/-- **Fixed-vertex flip connectivity for regular triangulations.** Let $A \subset \mathbb{R}^d$
be a nonempty finite point configuration. The graph whose vertices are
the regular triangulations of $A$ with vertex set exactly $A$, with two triangulations adjacent
when they differ by a single geometric bistellar flip, is connected. Hence any two such
triangulations are joined by a path of flips whose intermediate triangulations are all regular
and all have vertex set exactly $A$: the path never inserts or deletes a vertex.

A triangulation here is a finite set of affinely independent vertex sets, each with one more
element than the affine dimension of $A$, covering the convex hull of $A$ and meeting pairwise
in common faces; it is regular when it is exactly the set of maximal cells of the subdivision
induced by some lifting (height) function, that is, the maximal vertex sets on which some affine
function lies below the lifting and is tight. A geometric bistellar flip replaces, for a circuit
with Radon partition and a disjoint nonempty link complex, one of the two triangulations of the
circuit (each joined with every simplex of the link) by the other.

Finiteness is encoded by $A$ being a `Finset`; nonemptiness is the hypothesis `hA` (the empty
configuration admits no regular triangulation, so its flip graph has no vertices). Maximal
simplices are taken relative to the affine dimension of $A$, so configurations lying in a proper
affine subspace are covered without a full-dimensionality assumption.

Source: L. Pournin and T. M. Liebling, "Constrained paths in the flip-graph of regular
triangulations", Computational Geometry 37 (2007), no. 2, 134-140,
https://doi.org/10.1016/j.comgeo.2006.07.001, Section 2 (definitions) and Section 3
(Theorem 8 and Corollary 9). -/
public theorem_wanted regular_flip_graph_connected (d : ℕ)
    (A : Finset (Point d))
    (hA : A.Nonempty) :
    (flipGraph d A).Connected

end MathlibExt.Geometry.FixedVertexFlipConnectivityWanted
