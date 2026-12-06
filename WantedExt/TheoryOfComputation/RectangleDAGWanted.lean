/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.TheoryOfComputation.RectangleDAGWanted

open MathlibExt.Computability.CommunicationComplexity

universe uX uY uO uV

/-- A directed graph with a distinguished root, input-set labels, and output labels at sinks. -/
structure RectangleDAGData (X : Type uX) (Y : Type uY) (O : Type uO) (V : Type uV) where
  graph : Digraph V
  root : V
  rectangle : V → Set (X × Y)
  output : (v : V) → (¬ ∃ w, graph.Adj v w) → O

/-- **Rectangle-DAGs for a total two-party search problem.** A labelled directed graph is
represented by `RectangleDAG` exactly when it is acyclic, its root has no incoming edges,
its out-degree is at most two, every vertex label is a combinatorial rectangle, its root
label is the full input product, every non-sink rectangle is covered by its children's
rectangles, and every sink output is valid throughout its rectangle. The representation
preserves the vertices, root, edges, rectangle points, and sink outputs.

The vertex type is finite, as in the cited sources, even though the terse page omits this
hypothesis. Its size is the natural-number node count `Fintype.card V`, counting a shared
vertex once. The input and output types need not be finite. Unary nodes are allowed, and
the covering rectangles may overlap. The root condition follows the rooted-DAG convention
in Garg–Göös–Kamath–Sokolov, §§2.1–2.2.

Tree-like instances give ordinary protocols; their communication cost is `Protocol.depth`.
General instances describe the communication content of monotone circuits and dag-like proofs.

Sources: A. A. Razborov, "Unprovability of lower bounds on circuit size in certain fragments of
bounded arithmetic", Izvestiya Mathematics 59 (1995), 205–227; D. Sokolov, "Dag-like communication
and its applications", CSR (2017); P. Pudlák, "On extracting computations from propositional
proofs", FSTTCS (2010); A. Garg, M. Göös, P. Kamath and D. Sokolov, "Monotone circuit lower bounds
from resolution", STOC (2018), Theory of Computing 16 (2020), §§2.1–2.2. -/
theorem_wanted rectangleDAG_model (X : Type uX) (Y : Type uY) (O : Type uO) (V : Type uV)
    [Fintype V] (S : Set (X × Y × O)) (hTotal : ∀ x y, ∃ o, (x, y, o) ∈ S) :
    (∀ d : RectangleDAGData X Y O V,
      (∃ D : RectangleDAG V X Y O (fun x y o => (x, y, o) ∈ S),
        D.root = d.root ∧
        (∀ v w, w ∈ D.children v ↔ d.graph.Adj v w) ∧
        (∀ v, (D.label v).points = d.rectangle v) ∧
        (∀ v (hv : D.children v = ∅) (hv' : ¬ ∃ w, d.graph.Adj v w),
          D.output v hv = d.output v hv')) ↔
      (∀ v, ¬ Relation.TransGen d.graph.Adj v v) ∧
      (∀ v, ¬ d.graph.Adj v d.root) ∧
      (∀ v, Nat.card { w : V // d.graph.Adj v w } ≤ 2) ∧
      (∀ v, ∃ R : Rectangle X Y, d.rectangle v = R.points) ∧
      d.rectangle d.root = Set.univ ∧
      (∀ v, (∃ w, d.graph.Adj v w) →
        ∀ x y, (x, y) ∈ d.rectangle v →
          ∃ w, d.graph.Adj v w ∧ (x, y) ∈ d.rectangle w) ∧
      (∀ v (hv : ¬ ∃ w, d.graph.Adj v w), ∀ x y,
        (x, y) ∈ d.rectangle v → (x, y, d.output v hv) ∈ S)) ∧
    (∀ D : RectangleDAG V X Y O (fun x y o => (x, y, o) ∈ S),
      D.size = Fintype.card V)

end MathlibExt.TheoryOfComputation.RectangleDAGWanted
