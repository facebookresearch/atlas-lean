/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin

/-! # Edge-ID layers, orientation maps and permutation certificates -/

namespace SimpleGraph.PetersenTwoFactorization
open Finset Function
variable {V E : Type*} (M : EdgeIndexedMultigraph V E)

/-- **Incident edge IDs inside a layer.** A pair of parallel edges contributes
two different IDs. The underlying multigraph is loopless, so every included edge
contributes one incidence at each of two different vertices.

Source: van den Heuvel and Toft, [*2-Factors in Graphs*, §1, pp. 1–2](https://arxiv.org/pdf/2510.11486v2#page=2), spanning regular subgraphs. -/
@[expose] public def incident [DecidableEq V] (S : Finset E) (v : V) :=
    S.filter fun e => v ∈ M.ends e

/-- **An undirected spanning two-factor.** On the fixed vertex type every vertex
has exactly two incident edges in this layer. A two-cycle of parallel edges is
allowed, and the layer need not be connected or Hamiltonian.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2). -/
@[expose] public def TwoFactor [DecidableEq V] (S : Finset E) := ∀ v, (incident M S v).card = 2

/-- **Partition into labeled spanning two-factors.** Every ID in the specified
support occurs in exactly one of the `k` pairwise disjoint layers, and each layer
is two-regular on all original vertices, not merely on its incident support.

Source: J. Petersen, *Die Theorie der regulären graphs* (not read; unverified); van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); iterated removal gives the partition. -/
@[expose] public def Factors [DecidableEq V] [DecidableEq E] (S : Finset E) {k : ℕ} (F :
    Fin k → Finset E) := univ.biUnion F = S ∧ Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      ∀ i, TwoFactor M (F i)

/-- **Endpoint fiber within an edge set.** Used for the outgoing and incoming
IDs of an oriented multigraph. Direction records one tail and one head per ID.

Source: van den Heuvel–Toft, [§1, Thms. 1.2–1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); labeled incidence formulation derived here. -/
@[expose] public def fiber [DecidableEq V] (S : Finset E) (f : E → V) (v : V) :=
    S.filter fun e => f e = v

/-- **Balanced orientation on a support.** On each selected ID the unordered
pair of the tail and head must be its actual endpoints. At each vertex exactly `k`
selected IDs leave and exactly `k` enter; no condition is imposed on unused IDs.

Source: van den Heuvel–Toft, [§1, Thms. 1.2–1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); the orientation is constructed here by matching incidences. -/
@[expose] public def Balanced [DecidableEq V] (S : Finset E) (k : ℕ) (a b : E → V) :=
    (∀ e ∈ S, M.ends e = s(a e, b e)) ∧ ∀ v, (fiber S a v).card = k ∧ (fiber S b v).card = k

/-- **A directed spanning layer.** Every vertex has one incoming and one outgoing
edge ID in the selected layer. For a loopless orientation these are two distinct
IDs, even when the underlying neighbors coincide in a parallel two-cycle. The predicate
itself only counts fibers of the supplied maps; it does not check them against a graph.

Source: van den Heuvel–Toft, [§1, Thms. 1.2–1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2), relation to bipartite one-factors. -/
@[expose] public def DirectedFactor [DecidableEq V] (a b : E → V) (T : Finset E) := ∀ v,
    (fiber T a v).card = 1 ∧ (fiber T b v).card = 1

/-- **Permutation table of the two-factorization.** For each layer and each
vertex, the table names the single outgoing ID and its next vertex. The ID table
is a bijection onto the specified support, not just a map to unordered endpoint
pairs. Permutation cycles can have length two, using two different parallel IDs.

Source: van den Heuvel–Toft, [§1, Thms. 1.2–1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); permutation-cycle presentation of the factorization derived here. -/
public structure Routing (M : EdgeIndexedMultigraph V E) (S : Finset E) (k : ℕ) where
  /-- Successor in the directed cycle through each vertex of the layer. -/
  next : Fin k → Equiv.Perm V
  /-- The unique original ID used at each layer and tail. -/
  edge : (Fin k × V) ≃ ↥S
  /-- Each reported step is a genuine edge with exactly these endpoints. -/
  ends : ∀ i v, M.ends (edge (i, v)).val = s(v, next i v)

/-- **Read the undirected edge set of one permutation layer.** It contains one
ID per tail, independently of any repetitions among *unordered* endpoint pairs.

Source: van den Heuvel–Toft, [§1, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); the labeled table decoder is derived here. -/
@[expose] public def Routing.layer [Fintype V] [DecidableEq E] {S : Finset E} {k : ℕ} (D :
    Routing M S k) (i : Fin k) := univ.image fun v => (D.edge (i, v)).val

/-- **The actual edge-indexed restriction of a layer.** Keep the whole vertex
type and use precisely the selected edge IDs as a subtype. Thus the layer degree
can be read using the existing multigraph degree API, with no collapse of parallels.

Source: van den Heuvel–Toft, [§1, pp. 1–2](https://arxiv.org/pdf/2510.11486v2#page=2); spanning subgraph with a specified ID subset. -/
@[expose] public def restrict (T : Finset E) : EdgeIndexedMultigraph V ↥T where
  ends e := M.ends e.val
  loopless e := M.loopless e.val

/-- **Check the individual candidate layers on a support.** No assumptions
about orientation, connectedness or regularity are made by this exhaustive filter.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); finite reference checker derived here. -/
@[expose] public def candidates [Fintype V] [DecidableEq V] (S : Finset E) :=
    S.powerset.filter fun T => ∀ v, (incident M T v).card = 2

/-- **Enumerate the exact labeled decompositions.** Choose a genuine two-factor,
erase its IDs, and recurse. At zero layers the remaining support must be empty.
The enumeration distinguishes layer order as well as parallel edge labels.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); exhaustive enumeration derived here. -/
@[expose] public def partitions [Fintype V] [DecidableEq V] [DecidableEq E] : (k :
    ℕ) → Finset E → Finset (Fin k → Finset E)
  | 0, S => if S = ∅ then {Fin.elim0} else ∅
  | k + 1, S => (candidates M S).biUnion fun T => (partitions k (S \ T)).image (Fin.cons T)

/-- **Edge-indexing an ordinary simple graph.** Use the graph's actual unordered
edges as IDs. No duplicate edge or loop is manufactured in passing to the theorem's
multigraph representation.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); simple-graph specialization. -/
@[expose] public def simpleModel (G : SimpleGraph V) : EdgeIndexedMultigraph V G.edgeSet where
  ends := Subtype.val
  loopless e v eq := G.loopless.irrefl v (G.mem_edgeSet.mp (eq ▸ e.prop))

end SimpleGraph.PetersenTwoFactorization
