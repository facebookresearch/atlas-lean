/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CutConductance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for cut conductance and degree-preserving induced subgraphs

`MathlibExtTest.GraphTheory.CutConductance.triangleWithLoop` has three triangle edges and a
loop at vertex zero;
`MathlibExtTest.GraphTheory.CutConductance.degree_zero` verifies its loop-once degree.
`MathlibExtTest.GraphTheory.CutConductance.retained` keeps vertices zero and one, with an
internal edge, an internal loop and two boundary edges. The tests exercise all four conclusions of
`WantedExt.GraphTheory.CutConductance.cutConductanceAndDegreePreservingInducedSubgraphs`.
`MathlibExtTest.GraphTheory.CutConductance.loopGraph` tests the value one when no cut is
admissible.

Sources: T. Saranurak and D. Wang, *Expander decomposition and pruning: faster, stronger, and
simpler*, Proc. SODA 2019, pp. 2616–2635, doi:10.1137/1.9781611975482.162, §1 with footnote 1
and Definition 3.1 in §3.1; arXiv:1812.08958v2.
-/

@[expose] public section

namespace MathlibExtTest.GraphTheory.CutConductance

open EndpointMapMultigraph
open WantedExt.GraphTheory.CutConductance

private abbrev triangleWithLoop : FiniteMultigraph where
  Vertex := Fin 3
  Edge := Fin 4
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := ![0, 1, 2, 0]
  end₂ := ![1, 2, 0, 0]

private def retained : Finset triangleWithLoop.Vertex := {0, 1}

private theorem degree_zero : triangleWithLoop.degree 0 = 3 := by
  rw [(cutConductanceAndDegreePreservingInducedSubgraphs triangleWithLoop).1]
  have he : incident triangleWithLoop.end₁ triangleWithLoop.end₂ 0 Finset.univ =
      ({0, 2, 3} : Finset (Fin 4)) := by
    ext e
    simp only [mem_incident, Finset.mem_univ, true_and]
    change (![0, 1, 2, 0] e = (0 : Fin 3) ∨ ![1, 2, 0, 0] e = (0 : Fin 3)) ↔
      e ∈ ({0, 2, 3} : Finset (Fin 4))
    fin_cases e <;> decide
  rw [he]
  exact_mod_cast (show ({0, 2, 3} : Finset (Fin 4)).card = 3 by decide)

example : (triangleWithLoop.boundaryDegree retained 0 : ℝ) = 1 ∧
    triangleWithLoop.degree 0 - (triangleWithLoop.induce retained).degree
      ⟨0, by simp [retained]⟩ = 1 := by
  have h := (cutConductanceAndDegreePreservingInducedSubgraphs triangleWithLoop).2.1
    retained 0 (by simp [retained])
  have hb : (triangleWithLoop.boundaryDegree retained 0 : ℝ) = 1 := by
    have he : incident triangleWithLoop.end₁ triangleWithLoop.end₂ 0
        (cut triangleWithLoop.end₁ triangleWithLoop.end₂ retained) =
        ({2} : Finset (Fin 4)) := by
      ext e
      simp only [mem_incident, mem_cut, Finset.mem_singleton]
      change (((![0, 1, 2, 0] e ∈ ({0, 1} : Finset (Fin 3))) ≠
        (![1, 2, 0, 0] e ∈ ({0, 1} : Finset (Fin 3)))) ∧
        (![0, 1, 2, 0] e = (0 : Fin 3) ∨ ![1, 2, 0, 0] e = (0 : Fin 3))) ↔
        e = (2 : Fin 4)
      fin_cases e <;> decide
    unfold FiniteMultigraph.boundaryDegree
    rw [he]
    norm_num
  exact ⟨hb, h.symm.trans hb⟩

example : (triangleWithLoop.degreePreservingInduce retained).degree
    ⟨0, by simp [retained]⟩ = 3 := by
  have h := (cutConductanceAndDegreePreservingInducedSubgraphs triangleWithLoop).2.2.1
    retained 0 (by simp [retained])
  exact h.trans degree_zero

example : (triangleWithLoop.degreePreservingInduce retained).conductance ≤
    (triangleWithLoop.induce retained).conductance :=
  (cutConductanceAndDegreePreservingInducedSubgraphs triangleWithLoop).2.2.2 retained

private abbrev loopGraph : FiniteMultigraph where
  Vertex := Unit
  Edge := Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := fun _ => ()
  end₂ := fun _ => ()

example : loopGraph.degree () = 1 := by
  erw [(cutConductanceAndDegreePreservingInducedSubgraphs loopGraph).1]
  simp [loopGraph, incident]

example : loopGraph.conductance = 1 := by
  classical
  have h : ∀ S : Finset loopGraph.Vertex, ¬loopGraph.IsAdmissibleCut S := by
    intro S
    by_cases hs : () ∈ S
    · have hc : Finset.univ \ S = ∅ := by
        ext v
        cases v
        simp [hs]
      unfold FiniteMultigraph.IsAdmissibleCut
      rw [hc]
      simp [FiniteMultigraph.volume, EndpointMapMultigraph.volume]
    · have he : S = ∅ := by
        ext v
        cases v
        simp [hs]
      simp [FiniteMultigraph.IsAdmissibleCut, he, FiniteMultigraph.volume,
        EndpointMapMultigraph.volume]
  simp [FiniteMultigraph.conductance, h]

end MathlibExtTest.GraphTheory.CutConductance
