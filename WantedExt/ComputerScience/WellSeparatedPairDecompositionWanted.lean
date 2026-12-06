/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.WellSeparatedPairDecomposition

/-!
# Well-separated pair decomposition

An explicit specification of the decomposition predicate, including its size.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

/-- **Well-separated pair decomposition and its size.** A finite collection `F` of unordered
blocks is an `s`-well-separated pair decomposition of the finite Euclidean point set `P`, of
size `m`, exactly when `s > 0`, each block has disjoint sides contained in `P` enclosed in closed
balls of a common nonnegative radius `r` with every inter-ball distance at least `s * r`, the
union of the blocks' distinct unordered cross-pairs is `P ⊗ P`, and `F.card = m`.
Radius zero and empty sides are allowed; different blocks may cover the same point pair.
This characterizes the existing decomposition predicate and counts unordered blocks.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020,
[Lecture 16](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf),
pp. 99–100, “Well Separated Pairs” and conditions (1)–(4) of “Well Separated Pair Decomposition”. -/
theorem_wanted isWellSeparatedPairDecomposition_iff_size (d : ℕ) (s : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    (F : Finset (Sym2 (Finset (EuclideanSpace ℝ (Fin d))))) (m : ℕ) :
    (IsWellSeparatedPairDecomposition s P F ∧ F.card = m) ↔
      0 < s ∧
      (∀ A B : Finset (EuclideanSpace ℝ (Fin d)), s(A, B) ∈ F →
        A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧
        ∃ (a b : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r ∧
          (A : Set _) ⊆ Metric.closedBall a r ∧ (B : Set _) ⊆ Metric.closedBall b r ∧
          ∀ x ∈ Metric.closedBall a r, ∀ y ∈ Metric.closedBall b r, s * r ≤ dist x y) ∧
      F.biUnion blockPairs = crossPairs P P ∧ F.card = m

end Cslib.Algorithms.Lean.Geometry
