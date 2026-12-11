/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Profile

/-!
# Razborov's bound for weighted complete graphs

For every probability vector `x`, the weighted complete graph with vertex weights `x` (that is,
the complete multipartite graphon with part sizes `x`) satisfies `t ≥ h(e)`, where `e` and `t`
are its edge and triangle densities and `h` is Razborov's function. Equivalently,
`h(1 - ∑ x i ^ 2) ≤ 1 - 3 ∑ x i ^ 2 + 2 ∑ x i ^ 3`.

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305, Claim 2.12
and the end of the proof of Theorem 1.2), among three weights with fixed sum and fixed sum of
pairwise products, the product is minimal only when the two largest are equal; hence a
minimizing weight vector has the form `(u, …, u, v)` with `v ≤ u`, whose triangle density is
`h(e)` (`triangleDensity_profile_eq`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

/-- **Razborov's bound for weighted complete graphs.** -/
theorem razborovTriangleDensity_le_triangleDensity_completeGraph {x : Fin n → ℝ}
    (hx : IsProbVec x) :
    razborovTriangleDensity (edgeDensity completeGraph x) ≤ triangleDensity completeGraph x := by
  sorry

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
