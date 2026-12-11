/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Extremal

/-!
# Structure of an extremal counterexample

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305), an
extremal configuration has a `0`-`1` matrix (`Extremal.zero_or_one`, Claim 2.4). If its graph is
not complete then: the edges have codegree less than the Lagrange multiplier (Claim 2.6), and the
complement is bipartite, with classes `U` and its complement such that every non-edge goes from a
vertex of `U` to a vertex outside `U` of smaller degree (`Extremal.structure_of_not_complete`,
Claims 2.5 and 2.7-2.9).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

/-- **Claim 2.4.** An extremal configuration has a `0`-`1` matrix. -/
theorem Extremal.zero_or_one {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
  sorry

/-- **Claims 2.5-2.9.** If the graph of an extremal configuration is not complete, its edges have
codegree less than the Lagrange multiplier and its complement is bipartite with classes `U` and
`Uᶜ`, every non-edge joining a vertex of `U` to a vertex of `Uᶜ` of smaller degree. -/
theorem Extremal.structure_of_not_complete {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) (hnc : ∃ p q, p ≠ q ∧ A p q = 0) :
    ∃ l m : ℝ, (∀ i, triDegree A x i = 2 * l * degree A x i + m) ∧
      (∀ i j, i ≠ j → A i j = 1 → codegree A x i j < l) ∧
      ∃ U : Finset (Fin n), ∀ i j, i ≠ j → A i j = 0 →
        ((i ∈ U ↔ j ∉ U) ∧ (i ∈ U → degree A x j < degree A x i)) := by
  sorry

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
