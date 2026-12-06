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

A self-loop has weight `1/2` and an edge between two distinct vertices has weight `1`; the
induced graphs keep the expected vertices, and expanders bound the conductance.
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

/-- The induced graph on `{false}` keeps exactly the vertices of `{false}`. -/
example : (edgeGraph.induce {false}).Vertex = {v : Bool // v ∈ ({false} : Finset Bool)} := rfl

/-- The degree-preserving induced graph has the vertices of the induced graph. -/
example (G : FiniteMultigraph) (S : Finset G.Vertex) :
    (G.degreePreservingInduce S).Vertex = (G.induce S).Vertex := rfl

/-- A `φ`-expander has conductance at least `φ`. -/
example (G : FiniteMultigraph) (φ : ℝ) (h : G.IsExpander φ) : φ ≤ G.conductance := h.2.2

end EndpointMapMultigraphFiniteMultigraphTest
