/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph

/-!
# Tests for finite multigraphs and cut conductance

A self-loop has weight `1/2` and contributes `1` to its vertex's degree; an edge between two
distinct vertices has weight `1` and crosses the cut of either endpoint.
-/

@[expose] public section

namespace EndpointMapMultigraphFiniteMultigraphTest

open EndpointMapMultigraph

/-- One vertex with one self-loop. -/
def loopGraph : FiniteMultigraph where
  Vertex := Unit
  Edge := Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  end₁ := fun _ => ()
  end₂ := fun _ => ()

/-- Two vertices joined by one edge. -/
def edgeGraph : FiniteMultigraph where
  Vertex := Bool
  Edge := Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  end₁ := fun _ => false
  end₂ := fun _ => true

example : loopGraph.loopOnceWeight () = 1 / 2 := by
  simp [FiniteMultigraph.loopOnceWeight, loopGraph]

example : edgeGraph.loopOnceWeight () = 1 := by
  simp [FiniteMultigraph.loopOnceWeight, edgeGraph]

/-- The self-loop is counted once in the degree. -/
example : loopGraph.degree () = 1 := by
  simp [FiniteMultigraph.degree, EndpointMapMultigraph.weightedDegree,
    FiniteMultigraph.loopOnceWeight, loopGraph]
  norm_num

/-- The edge crosses the cut of `{false}`. -/
example : edgeGraph.cutSize {false} = 1 := by
  simp [FiniteMultigraph.cutSize, EndpointMapMultigraph.cut, edgeGraph]

end EndpointMapMultigraphFiniteMultigraphTest
