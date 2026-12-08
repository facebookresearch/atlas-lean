/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

namespace MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition

/-- A subdivision replaces each edge by a nonempty directed path. Original vertices are
embedded injectively; path interiors are fresh and disjoint. Every vertex and edge of the
subdivision belongs to the original vertices or these replacement paths. This is a subdivision
predicate for loopless digraphs `G`: if `G` has a loop `u → u`, no `H` satisfies it, not even
`G` itself, since the replacement path of that loop starts and ends at the image of `u` and
must have no repeated vertex. -/
def IsSubdivision {s n : ℕ} (G : Digraph (Fin s)) (H : Digraph (Fin n)) : Prop :=
  ∃ ι : Fin s ↪ Fin n,
    ∃ interior : {e : Fin s × Fin s // G.Adj e.1 e.2} → List (Fin n),
      let path := fun e => ι e.val.1 :: (interior e ++ [ι e.val.2])
      (∀ e, (path e).Nodup ∧ (path e).IsChain H.Adj) ∧
      (∀ e, ∀ v ∈ interior e, ∀ u, v ≠ ι u) ∧
      (∀ e f, e ≠ f → List.Disjoint (interior e) (interior f)) ∧
      (∀ v, (∃ u, v = ι u) ∨ ∃ e, v ∈ interior e) ∧
      ∀ u v, H.Adj u v ↔ ∃ e, (u, v) ∈ (path e).zip (path e).tail

/-- The quotient has one vertex per nonempty part and edges between distinct parts
whenever an original edge crosses between them. Edges within a part are discarded. -/
def quotient {n : ℕ} (H : Digraph (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Digraph {A // A ∈ P.parts} where
  Adj A B := A ≠ B ∧ ∃ u ∈ A.val, ∃ v ∈ B.val, H.Adj u v

/-- A subdivision and partition with bounded part size and quotient in-degree.
The quotient is acyclic; its path lengths count edges, so a vertex list has length
`p.length - 1`. The predicate `depthBound` specifies the numerical bound. -/
def HasBoundedPartition {s : ℕ} (G : Digraph (Fin s)) (b inDegree : ℕ)
    (depthBound : ℕ → Prop) : Prop :=
  ∃ n : ℕ, ∃ H : Digraph (Fin n), IsSubdivision G H ∧
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)),
      (∀ A ∈ P.parts, A.card ≤ b) ∧
      WellFounded (quotient H P).Adj ∧
      (∀ A, ({B | (quotient H P).Adj B A} : Set _).ncard ≤ inDegree) ∧
      ∀ p : List {A // A ∈ P.parts},
        p.IsChain (quotient H P).Adj → p.Nodup → depthBound (p.length - 1)

/-- **Shalunov's low-degree DAG partition lemma.** A finite DAG on `s` vertices with
maximum in-degree `d > 1` admits, for every integer `d ≤ b ≤ s`, a subdivision and
partition into parts of size at most `b` whose acyclic quotient has in-degree at most
`2` and every directed path has fewer than `d * s / b` edges. The refinement permits
in-degree at most `d + 1` and depth at most `s / b`.

Acyclicity is expressed by well-founded adjacency on a finite vertex type. Quotient
self-loops are discarded, and path length counts edges. Bounds are cross-multiplied
by positive `b` to avoid truncated natural-number division.

Source: Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation",
CCC (2026), arXiv:2504.20950. -/
public theorem_wanted shalunov_dag_partition_wanted
    (s d b : ℕ) (G : Digraph (Fin s))
    (hdag : WellFounded G.Adj)
    (hdegree : (∀ v, ({u | G.Adj u v} : Set (Fin s)).ncard ≤ d) ∧
      ∃ v, ({u | G.Adj u v} : Set (Fin s)).ncard = d)
    (hd : 1 < d) (hdb : d ≤ b) (hbs : b ≤ s) :
    HasBoundedPartition G b 2 (fun ℓ => b * ℓ < d * s) ∧
      HasBoundedPartition G b (d + 1) (fun ℓ => b * ℓ ≤ s)

end MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition
