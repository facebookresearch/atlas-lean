/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Lattice.Nat

/-!
# Twin-width via red graphs

An uncontraction sequence of a nonempty finite simple graph starts with the partition of the
vertex set into one part and ends with the partition into singletons, one part splitting into
two nonempty parts at each step. At a partition, the red graph has the parts as vertices, two
distinct parts being adjacent exactly when the graph has both an edge and a nonedge between
them. The twin-width of the graph is the least `d` for which some such sequence keeps every
red degree at most `d`.

## Main definitions

* `SimpleGraph.RedAdj`: red adjacency of two parts.
* `SimpleGraph.redDegree`: the red degree of a part in a partition.
* `SimpleGraph.IsUncontractionStep` and `SimpleGraph.IsUncontractionSequence`: a single split,
  and a sequence from the one-part partition to the singletons.
* `SimpleGraph.twinWidth`: the twin-width.
* `MetaMathlibExt.FinGraph.BoundedTwinWidth`: one bound for a whole class.

The endpoints are written out rather than taken from the lattice on `Finpartition`: the first
partition has `Finset.univ` as its only part, and every part of the last is a singleton.
`twinWidth` is `sInf` of the set of admissible bounds, so it is the least such bound whenever
one exists, and `0` for an empty vertex type, where no partition has `Finset.univ` as a part.

## References

* S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version
  arXiv:2302.00352v3, §7, which defines uncontraction sequences, red graphs and twin-width
  just before Theorem 7.1.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- **Red adjacency of two parts.** Two distinct parts are adjacent in the red graph of a
partition exactly when the graph has both an edge and a nonedge between them. Edges inside a
part play no role.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352v3, §7. -/
def RedAdj (G : SimpleGraph V) (A B : Finset V) : Prop :=
  A ≠ B ∧ (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ (∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b)

/-- **Red adjacency is symmetric.** Swapping the two parts swaps the witnesses.

Source: proved here, from the definition. -/
theorem redAdj_comm {G : SimpleGraph V} {A B : Finset V} : G.RedAdj A B ↔ G.RedAdj B A := by
  constructor <;>
  · rintro ⟨hne, ⟨a, ha, b, hb, hab⟩, ⟨a', ha', b', hb', hab'⟩⟩
    exact ⟨hne.symm, ⟨b, hb, a, ha, hab.symm⟩, ⟨b', hb', a', ha', fun h => hab' h.symm⟩⟩

/-- **Two singleton parts are never red adjacent.** The one pair of vertices across them is an
edge or a nonedge, not both.

Source: proved here, from the definition. -/
theorem not_redAdj_singleton {G : SimpleGraph V} {u v : V} : ¬ G.RedAdj {u} {v} := by
  rintro ⟨-, ⟨a, ha, b, hb, hab⟩, ⟨a', ha', b', hb', hab'⟩⟩
  rw [Finset.mem_singleton] at ha hb ha' hb'
  exact hab' (ha' ▸ hb' ▸ ha ▸ hb ▸ hab)

variable [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **Red degree of a part.** The number of parts of the partition that are red adjacent to the
given one.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352v3, §7. -/
noncomputable def redDegree (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V))
    (A : Finset V) : ℕ :=
  (P.parts.filter (G.RedAdj A)).card

/-- **One step of an uncontraction sequence.** One part of the first partition splits into two
nonempty parts, and the others are unchanged.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352v3, §7. -/
def IsUncontractionStep (P Q : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∃ A ∈ P.parts, ∃ B C : Finset V, B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A ∧
    Q.parts = insert B (insert C (P.parts.erase A))

/-- **An uncontraction sequence.** It starts with the one-part partition of the vertex set, ends
after `n` steps with a partition all of whose parts are singletons, and splits one part in two
at every step.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352v3, §7. -/
def IsUncontractionSequence (P : ℕ → Finpartition (Finset.univ : Finset V)) (n : ℕ) : Prop :=
  (P 0).parts = {Finset.univ} ∧ (∀ A ∈ (P n).parts, ∃ v : V, A = {v}) ∧
    ∀ i < n, IsUncontractionStep (P i) (P (i + 1))

/-- **Twin-width.** The least `d` such that some uncontraction sequence of the graph has every
red degree at most `d` at every one of its partitions.

For a nonempty vertex type this is the least admissible bound. For an empty one no partition has
`Finset.univ` as a part, so no sequence exists and the value is `0`.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352v3, §7,
the definition preceding Theorem 7.1. -/
noncomputable def twinWidth (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | ∃ (n : ℕ) (P : ℕ → Finpartition (Finset.univ : Finset V)),
    IsUncontractionSequence P n ∧ ∀ i ≤ n, ∀ A ∈ (P i).parts, G.redDegree (P i) A ≤ d}

end SimpleGraph

namespace MetaMathlibExt.FinGraph

open scoped Classical in
/-- **The twin-width of a finite graph.** The twin-width of its underlying simple graph.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352v3, §7. -/
noncomputable def twinWidth (H : FinGraph) : ℕ :=
  haveI := H.fin
  letI := Fintype.ofFinite H.V
  letI := Classical.decEq H.V
  H.G.twinWidth

/-- **Bounded twin-width of a graph class.** A class of finite graphs has bounded twin-width when
one `d` bounds the twin-width of every nonempty member.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352v3, §7. -/
def BoundedTwinWidth (C : Set FinGraph) : Prop :=
  ∃ d : ℕ, ∀ H ∈ C, Nonempty H.V → H.twinWidth ≤ d

end MetaMathlibExt.FinGraph

end
