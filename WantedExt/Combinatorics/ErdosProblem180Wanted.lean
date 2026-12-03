/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 180
-/
module

public import Mathlib.Data.Fintype.Prod
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem180Wanted

/-! Source record `UM-00001978-Q001`. -/


/-- A finite simple graph on the vertex type `Fin vertNum`, given by a symmetric, loopless,
decidable adjacency relation. -/
structure SimpleFiniteGraph where
  /-- The number of vertices; the vertices are `Fin vertNum`. -/
  vertNum : Nat
  /-- The adjacency relation; `symm` and `loopless` make it symmetric and irreflexive. -/
  Adj : Fin vertNum → Fin vertNum → Prop
  symm : ∀ u v, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v
  /-- Decidability of `Adj`, used by `edgeCount` to count adjacent pairs. -/
  decAdj : DecidableRel Adj

/-- The number of edges of `G`: the number of ordered pairs of adjacent vertices, divided by two. -/
def edgeCount (G : SimpleFiniteGraph) : Nat :=
  letI : DecidableRel G.Adj := G.decAdj
  ((Finset.univ : Finset (Fin G.vertNum × Fin G.vertNum)).filter
    (fun p : Fin G.vertNum × Fin G.vertNum => G.Adj p.1 p.2)).card / 2

/-- `G` contains a copy of `H` as a not necessarily induced subgraph: some injective map from the
vertices of `H` to those of `G` sends adjacent pairs to adjacent pairs. -/
def ContainsSubgraph (G H : SimpleFiniteGraph) : Prop :=
  ∃ f : Fin H.vertNum → Fin G.vertNum, Function.Injective f ∧
    ∀ u v : Fin H.vertNum, H.Adj u v → G.Adj (f u) (f v)

/-- `ex(n;F)` is the maximum number of edges among graphs on exactly `n` vertices
that contain no member of `F` as a (not necessarily induced) subgraph, i.e. no
injective adjacency-preserving map. The comparison `ex(n;G) ≤ C * ex(n;F)` for
all large `n` is expressed without imposing an arbitrary value on the empty
maximum: it is equivalent to requiring that every `n`-vertex graph avoiding
`{G}` has its edge count bounded by `C` times the edge count of some
`n`-vertex graph avoiding `F`; when both feasible sets are empty the
condition holds vacuously, and when only the `F`-feasible set is empty it
fails for any witnessing `Ga`, matching the lattice supremum behaviour
without assigning the unsupported fallback value `0`. -/
def conjecture : Prop :=
  ∀ (F : Set SimpleFiniteGraph), Set.Finite F → F.Nonempty →
    ∃ G ∈ F, ∃ C : Nat, 0 < C ∧ ∃ n₀ : Nat, ∀ n : Nat, n ≥ n₀ →
      ∀ (Ga : SimpleFiniteGraph), Ga.vertNum = n →
        (∀ H ∈ ({G} : Set SimpleFiniteGraph), ¬ ContainsSubgraph Ga H) →
          ∃ (Fa : SimpleFiniteGraph), Fa.vertNum = n ∧
            (∀ H ∈ F, ¬ ContainsSubgraph Fa H) ∧ edgeCount Ga ≤ C * edgeCount Fa

-- Carried source audit `UM-00001978-Q001` (see the Moved/ record).

/--
Resolved false: The Lean conjecture quantifies over every finite nonempty F, so the folklore
counterexample refutes it directly. Checked against the Lean encoding with F = {K_{1,2}, 2K_2}:
every F-free graph has at most one edge, while a perfect matching (K_{1,2}-free, floor(n/2)
edges) and a star K_{1,n-1} (2K_2-free, n-1 edges) defeat any C, n0 for either choice of G.
Single target, refuted, matching resolved_false. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Erdős Problems #180,
https://www.erdosproblems.com/180; OpenAI, Ten Advances in Mathematics and Theoretical Computer
Science, Chapter 10 (2026), https://cdn.openai.com/pdf/ten-proofs-oai.pdf. Moved from
`OpenConjectures/Combinatorics/ErdosProblem180`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.ErdosProblem180Wanted
