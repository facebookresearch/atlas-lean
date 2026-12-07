/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924

/-!
# Red–blue Folkman graphs for triangles

The red edges form a spanning subgraph `R` of `G` and the blue edges form `G \ R`.
The general forbidden-clique Ramsey theorem produces the witness graph; colouring each
unordered pair by membership in `R.edgeSet` gives the red/blue subgraph conclusion.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.FolkmanGraphExistsErdosProblem582Wanted

open MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924Wanted

/-- Erdős Problem 582 (Erdős and Hajnal): there is a finite `K₄`-free graph `G` such that every
red/blue colouring of its edges (red edges `R ≤ G`, blue edges `G \ R`) has a monochromatic
triangle. -/
def kFourFreeEdgeRamseyForTriangles : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 ∧
    ∀ R ≤ G, ¬ R.CliqueFree 3 ∨ ¬ (G \ R).CliqueFree 3

/-- **A red–blue Folkman graph for triangles.** There is a finite simple graph `G` containing
no four-vertex clique such that, for every spanning red subgraph `R ≤ G`, either `R` or its
edge complement `G \ R` contains a triangle.

Source: J. Folkman, [*Graphs with Monochromatic Complete Subgraphs in Every Edge Coloring*]
(https://www.jstor.org/stable/2099355), SIAM J. Appl. Math. 18 (1970), p. 19, note 1. -/
theorem kFourFreeEdgeRamseyForTriangles_holds : kFourFreeEdgeRamseyForTriangles := by
  classical
  obtain ⟨n, G, hFourFree, hRamsey⟩ := cliqueFreeEdgeRamseyGraph_holds 2 3 le_rfl le_rfl
  refine ⟨n, G, hFourFree, ?_⟩
  intro R _
  let colour : Sym2 (Fin n) → Fin 2 := fun e ↦ if e ∈ R.edgeSet then 0 else 1
  obtain ⟨s, hs, i, hMono⟩ := hRamsey colour
  by_cases hZero : i = 0
  · left
    intro hFree
    refine hFree s ⟨?_, hs.card_eq⟩
    intro x hx y hy hxy
    by_cases hEdge : s(x, y) ∈ R.edgeSet
    · exact SimpleGraph.mem_edgeSet.mp hEdge
    · have hImpossible : (1 : Fin 2) = 0 := by
        simpa only [colour, if_neg hEdge, hZero] using hMono x hx y hy hxy
      exact ((by decide : (1 : Fin 2) ≠ 0) hImpossible).elim
  · right
    intro hFree
    refine hFree s ⟨?_, hs.card_eq⟩
    intro x hx y hy hxy
    apply (SimpleGraph.sdiff_adj G R x y).mpr
    refine ⟨hs.isClique hx hy hxy, ?_⟩
    intro hAdj
    have hEdge : s(x, y) ∈ R.edgeSet := SimpleGraph.mem_edgeSet.mpr hAdj
    have hRed : (0 : Fin 2) = i := by
      simpa only [colour, if_pos hEdge] using hMono x hx y hy hxy
    exact hZero hRed.symm

end MathlibExt.GraphTheory.FolkmanGraphExistsErdosProblem582Wanted
