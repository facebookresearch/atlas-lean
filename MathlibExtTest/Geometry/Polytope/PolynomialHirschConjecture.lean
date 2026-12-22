/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polytope.PolynomialHirschConjecture

/-!
# Diagnostics for the polynomial Hirsch conjecture

The statement is unfolded, and the two degenerate cases its docstring records are checked: the
empty polytope, whose graph has no vertices, and a one-point polytope, whose graph has one.
-/

open MathlibExt.Geometry.Polytope

-- The conjecture is exactly the bound, with one polynomial for every dimension and polytope.
example :
    polynomialHirschConjecture ↔
      ∃ p : Polynomial ℕ, ∀ (n : ℕ) (s : Finset (EuclideanSpace ℝ (Fin n))),
        (graph s).ediam ≤ ((p.eval (faceNumber s (dim s - 1)) : ℕ) : ℕ∞) :=
  Iff.rfl

-- The graph of the empty polytope has no vertices, so its diameter is `0`, not `⊤`.
example (n : ℕ) :
    (graph (∅ : Finset (EuclideanSpace ℝ (Fin n)))).ediam = 0 := by
  have : IsEmpty (Set.extremePoints ℝ
      (convexHull ℝ ((∅ : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) := by
    simp [extremePoints_empty]
  exact SimpleGraph.ediam_eq_zero_of_subsingleton

-- A one-point polytope has a single vertex, so its graph diameter is `0` as well.
example (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (graph ({x} : Finset (EuclideanSpace ℝ (Fin n)))).ediam = 0 := by
  have hsub : Subsingleton (Set.extremePoints ℝ
      (convexHull ℝ (({x} : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) := by
    constructor
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u = x := by simpa using extremePoints_convexHull_subset hu
    have hv' : v = x := by simpa using extremePoints_convexHull_subset hv
    simp [hu', hv']
  exact SimpleGraph.ediam_eq_zero_of_subsingleton
