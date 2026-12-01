/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.NNReal.Basic

/-! # Terminal spanning trees and Steiner trees

The ambient complete graph has a nonnegative symmetric cost for each pair. The
terminal minimum spanning tree uses only the terminals. A Steiner tree may use
other vertices of the same ambient type, and its edges use the same costs.

See Williamson and Shmoys, *The Design of Approximation Algorithms*, §2.7,
Exercise 2.5(a). The unordered-edge sum follows the Euclidean specialization
in `MathlibExt.Geometry.SteinerRatio`, but does not assume a Euclidean space.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST

open scoped BigOperators NNReal

/-- Nonnegative symmetric costs on a complete graph. The approximation statement
additionally assumes the triangle inequality. -/
structure Costs (V : Type*) where
  weight : V → V → ℝ≥0
  symmetric : ∀ x y, weight x y = weight y x

namespace Costs

variable {V : Type*} (d : Costs V)

/-- The cost of an unordered edge, independent of its orientation. -/
def edgeCost (e : Sym2 V) : ℝ≥0 := Sym2.lift ⟨d.weight, d.symmetric⟩ e

@[simp] theorem edgeCost_mk (x y : V) : d.edgeCost s(x, y) = d.weight x y := rfl

/-- The cost of a graph on a finite subset of vertices, counting each edge once. -/
noncomputable def graphCost {S : Finset V} (G : SimpleGraph S) : ℝ≥0 := by
  classical
  exact ∑ e ∈ G.edgeFinset, d.edgeCost (e.map Subtype.val)

/-- A tree of minimum cost among all trees whose vertex set is exactly the terminals. -/
def IsMST {R : Finset V} (T : SimpleGraph R) : Prop :=
  T.IsTree ∧ ∀ U : SimpleGraph R, U.IsTree → d.graphCost T ≤ d.graphCost U

/-- A minimum-cost tree connecting the terminals, with any finite choice of
additional ambient vertices allowed. -/
def IsMinimumSteinerTree (R : Finset V) {S : Finset V} (T : SimpleGraph S) : Prop :=
  R ⊆ S ∧ T.IsTree ∧
    ∀ (W : Finset V) (U : SimpleGraph W), R ⊆ W → U.IsTree → d.graphCost T ≤ d.graphCost U

end Costs
end Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST
