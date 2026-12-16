/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal

/-! # Tests for local homology at a point of a Euclidean open set -/

open AlgebraicTopology CategoryTheory ZeroObject Set

private noncomputable abbrev atPoint (G : AddCommGrpCat.{0}) (k : ℕ) {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (x : U) :=
  (relativeSingularHomologyFunctor _ G k).obj
    (TopPair.ofSubset (X := TopCat.of U) ({x}ᶜ : Set U))

-- For a zero-dimensional neighborhood the puncture is empty.
noncomputable example (G : AddCommGrpCat.{0}) {U : Set (EuclideanSpace ℝ (Fin 0))}
    (hU : IsOpen U) (x : U) : atPoint G 0 x ≅ G := openEuclideanLocalHomologyIso G 0 0 hU x

-- At an arbitrary point of an open subset of the line, the local group is in degree one.
noncomputable example (G : AddCommGrpCat.{0}) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : IsOpen U) (x : U) : atPoint G 1 x ≅ G := openEuclideanLocalHomologyIso G 1 1 hU x

noncomputable example (G : AddCommGrpCat.{0}) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : IsOpen U) (x : U) : atPoint G 0 x ≅ 0 := openEuclideanLocalHomologyIso G 1 0 hU x

-- Positive degree alone is not sufficient: the dimension must match.
noncomputable example (G : AddCommGrpCat.{0}) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (x : U) : atPoint G 1 x ≅ 0 := openEuclideanLocalHomologyIso G 3 1 hU x
