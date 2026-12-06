/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.MatrixSemigroupIntersection

@[expose] public section

namespace MathlibExt.GroupTheory.MatrixSemigroupIntersectionWanted

/-- The semigroup intersection problem for two finite sets of square integer matrices
of the same size has a yes-instance exactly when two nonempty words in the respective
sets of generators have equal ordered products.

The imported predicate `Matrix.SemigroupIntersection G H` is defined by
`∃ M, M ∈ Matrix.generatedSemigroup (fun g : G ↦ g.val) ∧
  M ∈ Matrix.generatedSemigroup (fun h : H ↦ h.val)`.
Here `Matrix.generatedSemigroup A = Subsemigroup.closure (Set.range A)`.
Thus generators may repeat, and the identity is not automatically adjoined (it may
still arise as a nonempty product). Each word below has a first generator and a list
tail; an empty tail represents a singleton word.

Source: R. Dong, "Recent advances in algorithmic problems for semigroups",
ACM SIGLOG News 10(4):3–23 (2023), doi:10.1145/3636362.3636365;
arXiv:2309.10943v1, §1, problem (v) and the following paragraph.
The source asks whether the intersection is empty; here a yes-instance means it is
nonempty. -/
theorem_wanted semigroupIntersection_iff_products (n : ℕ)
    (G H : Finset (Matrix (Fin n) (Fin n) ℤ)) :
    Matrix.SemigroupIntersection G H ↔
      ∃ (g : G) (gs : List G) (h : H) (hs : List H),
        gs.foldl (fun P a ↦ P * a.val) g.val =
          hs.foldl (fun P a ↦ P * a.val) h.val

end MathlibExt.GroupTheory.MatrixSemigroupIntersectionWanted
