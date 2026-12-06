/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Euclidean.Menelaus
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

@[expose] public section

namespace MathlibExt.Geometry.NewtonGaussLineWanted

/-- **Newton–Gauss line.** Four lines in the Euclidean plane, no two parallel and no three
concurrent, have six distinct pairwise intersections. The midpoints of their three diagonals
are pairwise distinct and collinear; their common line is the Newton–Gauss line.

The lines are indexed by `0, 1, 2, 3`. The diagonals join `p 0 1` to `p 2 3`, `p 0 2` to
`p 1 3`, and `p 0 3` to `p 1 2`, so each diagonal joins intersections sharing no line.
The prerequisite Menelaus theorem is `MetaMathlibExt.menelaus`.

Sources: https://en.wikipedia.org/wiki/Newton%E2%80%93Gauss_line, sections "Complete
quadrilaterals" and "Existence of the Newton–Gauss line"; K. S. Kedlaya, *Geometry Unbound*,
version of 17 January 2006, §8.4, Problem 2, https://kskedlaya.org/geometryunbound/gu-060118.pdf;
R. A. Johnson, *Modern Geometry* (1929), §§89–91, pp. 61–62. -/
public theorem_wanted newtonGaussLine
    (L : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hline : ∀ i, Module.finrank ℝ (L i).direction = 1)
    (hnonparallel : ∀ i j, i ≠ j → ¬ (L i).Parallel (L j))
    (hsymm : ∀ i j, i ≠ j → p i j = p j i)
    (hinc : ∀ i j, i ≠ j → p i j ∈ L i ∧ p i j ∈ L j)
    (hno3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∀ P, P ∈ L i → P ∈ L j → P ∉ L k) :
    let q : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      ![p 0 1, p 0 2, p 0 3, p 1 2, p 1 3, p 2 3]
    let m₁ := midpoint ℝ (p 0 1) (p 2 3)
    let m₂ := midpoint ℝ (p 0 2) (p 1 3)
    let m₃ := midpoint ℝ (p 0 3) (p 1 2)
    Function.Injective q ∧ m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃ ∧
      Collinear ℝ ({m₁, m₂, m₃} : Set (EuclideanSpace ℝ (Fin 2)))

end MathlibExt.Geometry.NewtonGaussLineWanted
