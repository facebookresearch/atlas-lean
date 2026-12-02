/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős–Gallai cycle decomposition conjecture
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosGallaiCycleDecompositionWanted

/-!
UnsolvedMath record `EP-184` (numeric record id `1981`), pinned at Hugging Face
revision `b9437975f3c873f635a13c48f8b022f5ba80898a`.
-/

/-- A vertex-simple cycle in `G`, packaged with its root.
This is the same three-field cycle data as in the Hajós entry, kept local so
this resolved statement does not depend on that still-open conjecture. -/
structure CycleData {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- The vertex at which the cycle starts and ends. -/
  root : Fin n
  /-- The closed walk from `root` to itself; `isCycle` requires it to be a cycle. -/
  walk : G.Walk root root
  isCycle : walk.IsCycle

/-- A decomposition piece: either a vertex-simple cycle or a single existing graph edge. -/
abbrev PieceData {n : ℕ} (G : SimpleGraph (Fin n)) :=
  CycleData G ⊕ G.edgeSet

/-- The edge set covered by a single piece: the cycle's edges, or the singleton
of the given edge. -/
def PieceData.edgeSet {n : ℕ} {G : SimpleGraph (Fin n)} :
    PieceData G → Set (Sym2 (Fin n))
  | .inl c => c.walk.edgeSet
  | .inr e => {e.1}

/-- A family of pieces decomposes `G` when every edge belongs to exactly one
member of the family: the pieces are pairwise edge-disjoint and cover every
graph edge. -/
def IsDecomposition {n k : ℕ} (G : SimpleGraph (Fin n))
    (pieces : Fin k → PieceData G) : Prop :=
  ∀ e ∈ G.edgeSet, ∃! i : Fin k, e ∈ (pieces i).edgeSet

/-- There is one absolute constant `C` such that every finite undirected simple
graph on `n` vertices has its edge set decomposed into at most `C * n` pieces,
each a vertex-simple cycle or a single existing graph edge. No connectedness or
Eulerian hypothesis is imposed.
Normalization note: the sources state the bound as `O(n)`; the all-`n` form
with one uniform positive natural `C` and `k ≤ C * n` for every `n` is
equivalent to the asymptotic formulation after enlarging `C` over finitely many
small orders. -/
def conjecture : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ k : ℕ, k ≤ C * n ∧
        ∃ pieces : Fin k → PieceData G, IsDecomposition G pieces

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed: Kim (arXiv:2610.07840) proves the
Erdős–Gallai cycle decomposition conjecture (O(n) cycles and edges), with two further
independent Lean-checked proofs. The local CycleData copy is proved equivalent to the base
statement. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: J. Kim, "A proof of the Erdős–Gallai cycle decomposition conjecture",
arXiv:2610.07840 (2026), https://arxiv.org/abs/2610.07840; Erdős Problem a Day, #184: three
claimed proofs, two Lean replays and a bridge (2026-10-20),
https://www.erdosproblemaday.com/day/184-erdos-gallai-three-proofs-two-lean-replays-and-a-bridge;
T. F. Bloom, Erdős Problem #184, https://www.erdosproblems.com/184. Moved from
`OpenConjectures/Combinatorics/ErdosGallaiCycleDecomposition`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosGallaiCycleDecompositionWanted
