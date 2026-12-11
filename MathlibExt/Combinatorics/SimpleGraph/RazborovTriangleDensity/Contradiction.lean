/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.CompleteGraph
public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Structure

/-!
# No extremal counterexample exists

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305), the graph
of an extremal configuration is complete: otherwise its complement contains an induced `4`-cycle
(Claim 2.10), which for triangles contradicts the second-order condition of Claim 2.11. A
complete extremal configuration contradicts Razborov's bound for weighted complete graphs
(`razborovTriangleDensity_le_triangleDensity_completeGraph`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

/-- **No extremal counterexample.** -/
theorem Extremal.false {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) : False := by
  sorry

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
