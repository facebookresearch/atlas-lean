/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import MathlibExt.GraphTheory.SizeRamseyPathsCyclesErdosProblem720CycleSizeRamseySubquadraticHolds

/-!
# Subquadratic size-Ramsey numbers of paths

For the path on `n` vertices, use the host for the cycle on `n` vertices and then forget the
closing edge. The host edge budget and the vertex-count index are unchanged.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007Wanted

open Filter
open MathlibExt.GraphTheory.SizeRamseyPathsCyclesErdosProblem720Wanted

/-- The edges of `G` that the colouring `c` gives colour `b`, as a graph on the vertices of `G`. -/
def colourClass {V : Type*} (G : SimpleGraph V) (c : Sym2 V → Bool) (b : Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ G.edgeSet ∧ c e = b}

/-- `G → P_n`: every 2-colouring of the edges of `G` has a monochromatic copy (not necessarily
induced) of the path `P_n` on `n` vertices. -/
def ArrowsPath {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ c : Sym2 V → Bool, ∃ b, (SimpleGraph.pathGraph n).IsContained (colourClass G c b)

/-- Part (b): `r̂(P_n) / n² → 0`; that is, for every `ε > 0` and all large `n` some graph
`G → P_n` has at most `ε n²` edges. -/
def sizeRamseyPathSubquadratic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (G : SimpleGraph (Fin m)), ArrowsPath G n ∧
    (G.edgeSet.ncard : ℝ) ≤ ε * n ^ 2

private theorem colourClass_adj_iff {V : Type*} (G : SimpleGraph V) (c : Sym2 V → Bool)
    (b : Bool) {x y : V} : (colourClass G c b).Adj x y ↔ G.Adj x y ∧ c s(x, y) = b := by
  simp only [colourClass, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq, SimpleGraph.mem_edgeSet]
  exact ⟨And.left, fun h ↦ ⟨h, G.ne_of_adj h.1⟩⟩

/-- **The size-Ramsey numbers of paths are subquadratic.** For every $\varepsilon>0$ and all
sufficiently large $n$, there is a simple graph on `Fin m` for some `m`, with at most
$\varepsilon n^2$ edges, whose every two-colouring of the edges contains a monochromatic,
not necessarily induced copy of the path on $n$ vertices.

Source: Y. Kohayakawa, Oberwolfach Reports 3 (2006), issue 4, p. 2914, Problem 1(b),
[DOI:10.4171/OWR/2006/48](https://doi.org/10.4171/OWR/2006/48). The subquadratic bound is
derived here from the cycle case. -/
theorem sizeRamseyPathSubquadratic_holds : sizeRamseyPathSubquadratic := by
  intro ε hε
  refine (cycleSizeRamseySubquadratic_holds ε hε).mono ?_
  intro n hn
  obtain ⟨m, G, hEdges, hRamsey⟩ := hn
  refine ⟨m, G, ?_, hEdges⟩
  intro c
  let R := colourClass G c false
  have hR : R ≤ G := by
    intro x y h
    exact ((colourClass_adj_iff G c false).mp h).1
  have hBlue : G \ R ≤ colourClass G c true := by
    intro x y h
    obtain ⟨hG, hNotRed⟩ := (SimpleGraph.sdiff_adj G R x y).mp h
    refine (colourClass_adj_iff G c true).mpr ⟨hG, ?_⟩
    cases hc : c s(x, y) with
    | false => exact (hNotRed ((colourClass_adj_iff G c false).mpr ⟨hG, hc⟩)).elim
    | true => rfl
  have hPath : (SimpleGraph.pathGraph n).IsContained (SimpleGraph.cycleGraph n) :=
    SimpleGraph.IsContained.of_le SimpleGraph.pathGraph_le_cycleGraph
  rcases hRamsey R hR with hRed | hCycleBlue
  · exact ⟨false, hPath.trans hRed⟩
  · exact ⟨true, hPath.trans (hCycleBlue.trans (SimpleGraph.IsContained.of_le hBlue))⟩

end MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007Wanted
