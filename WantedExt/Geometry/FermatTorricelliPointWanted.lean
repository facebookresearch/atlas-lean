/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Euclidean.FermatTorricelli
public import Mathlib.Analysis.Convex.Side
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MathlibExt.Geometry.FermatTorricelliPointWanted

open scoped EuclideanGeometry

/-- **The Fermat–Torricelli point.** For a nondegenerate triangle in a real Euclidean affine
plane, if every vertex angle is below `2 * Real.pi / 3`, the sum of distances to the vertices
has a unique global minimizer. It lies in the triangle's interior, subtends three angles of
`2 * Real.pi / 3`, and is the first isogonic center: the unique common point of the lines from
each vertex to the outward equilateral apex on the opposite side. Outward means strictly on
the opposite side of that side's affine line from the remaining vertex.

If a vertex angle is at least `2 * Real.pi / 3`, that vertex strictly minimizes the sum of
distances among all other points, including when the angle equals the threshold. At most one
vertex angle reaches the threshold, and these cases exhaust all triangles.

The indices of `v = ![A, B, C]` are in `Fin 3`, so addition cycles through the vertices.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §§352 and 355, pp. 218–222,
https://archive.org/details/bwb_P9-AFM-481; Boris S. Mordukhovich and Nguyen Mau Nam,
*The Fermat–Torricelli problem and Weiszfeld's algorithm in the light of convex analysis*,
Journal of Applied and Numerical Optimization 1 (2019), 205–215, Propositions 2.3 and 2.6
and Example 2.2, https://doi.org/10.23952/jano.1.2019.3.02; Wikipedia, *Fermat point*,
https://en.wikipedia.org/w/index.php?title=Fermat_point&oldid=1362724695. -/
theorem_wanted fermatTorricelliPoint_wanted
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let v : Fin 3 → P := ![A, B, C]
    let f : P → ℝ := (⟨v, hABC⟩ : Affine.Triangle ℝ P).vertexDistanceSum
    let θ : ℝ := 2 * Real.pi / 3
    let α : Fin 3 → ℝ := fun i => ∠ (v (i + 1)) (v i) (v (i + 2))
    ((∀ i, α i < θ) → ∃ F : P,
      IsMinOn f Set.univ F ∧
      (∀ X, IsMinOn f Set.univ X → X = F) ∧
      F ∈ (⟨v, hABC⟩ : Affine.Triangle ℝ P).interior ∧
      (∀ i, ∠ (v i) F (v (i + 1)) = θ) ∧
      ∃ apex : Fin 3 → P,
        (∀ i,
          dist (apex i) (v (i + 1)) = dist (v (i + 1)) (v (i + 2)) ∧
          dist (apex i) (v (i + 2)) = dist (v (i + 1)) (v (i + 2)) ∧
          (affineSpan ℝ {v (i + 1), v (i + 2)}).SOppSide (v i) (apex i)) ∧
        (∀ X, (∀ i, X ∈ affineSpan ℝ {v i, apex i}) ↔ X = F)) ∧
    (∀ i, θ ≤ α i → ∀ X, X ≠ v i → f (v i) < f X) ∧
    (∀ i j, θ ≤ α i → θ ≤ α j → i = j) ∧
    ((∀ i, α i < θ) ∨ ∃ i, θ ≤ α i)

end MathlibExt.Geometry.FermatTorricelliPointWanted
