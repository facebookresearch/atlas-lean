/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cycles and odd paths of the DCJ adjacency graph

Genomes on the same `N` genes are simple graphs on the extremities `Fin (2N)` (gene `g` has the
extremities `2g` and `2g + 1`) in which each extremity lies in at most one adjacency. The
components of the adjacency graph `AG(A, B)` correspond to the connected components of the union
graph `A ⊔ B` on the extremities: a component is a cycle (`IsCycleComponent`) when every extremity
in it lies in an adjacency of `A` and in an adjacency of `B`, and an odd path
(`IsOddPathComponent`) when it is not a cycle and has an odd number of extremities. `numCycles`
and `numOddPaths` count them; they are the `C` and `I` of the double-cut-and-join distance formula
`d_DCJ(A, B) = N - (C + I/2)`.

The definitions keep the namespace `WantedExt.Biology.ComputationalBiology.DCJDistanceWanted` of
the module that first stated them, which states the distance formula over them.

Sources: A. Bergeron, J. Mixtacki and J. Stoye, "A unifying view of genome rearrangements",
WABI 2006, LNBI 4175, Springer, pp. 163-173, 2006, doi:10.1007/11851561_16.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.DCJDistanceWanted

variable {N : ℕ}

/-- The component `K` of `A ⊔ B` corresponds to a cycle of the adjacency graph: every extremity
in `K` lies in an adjacency of `A` and in an adjacency of `B`. -/
def IsCycleComponent (A B : SimpleGraph (Fin (2 * N))) (K : (A ⊔ B).ConnectedComponent) :
    Prop :=
  ∀ v, (A ⊔ B).connectedComponentMk v = K → (∃ w, A.Adj v w) ∧ ∃ w, B.Adj v w

/-- The component `K` of `A ⊔ B` corresponds to an odd path of the adjacency graph: it is not a
cycle and has an odd number of extremities (the edges of its path). -/
def IsOddPathComponent (A B : SimpleGraph (Fin (2 * N))) (K : (A ⊔ B).ConnectedComponent) :
    Prop :=
  ¬ IsCycleComponent A B K ∧ Odd (Nat.card {v // (A ⊔ B).connectedComponentMk v = K})

/-- The number `C` of cycles of the adjacency graph. -/
noncomputable def numCycles (A B : SimpleGraph (Fin (2 * N))) : ℕ :=
  Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K}

/-- The number `I` of odd paths of the adjacency graph. -/
noncomputable def numOddPaths (A B : SimpleGraph (Fin (2 * N))) : ℕ :=
  Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K}

end WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
