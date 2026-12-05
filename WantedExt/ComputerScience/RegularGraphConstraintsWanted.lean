/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation

/-!
# Regular graph constraints over heaps

Kuncak and Rinard model a heap with two pointer fields as a finite graph
`⟨V, s₁, s₂, null, root⟩`. A *regular graph constraint* is a finite graph `G'` of the same
kind. A graph `G` satisfies the constraint when there is a homomorphism from `G` to `G'`
that sends exactly the root to the root of `G'` and exactly `null` to the `null` of `G'`. So
`G'` summarizes the heap shapes it allows.

This file defines graphs (`PointerGraph`), heaps (`PointerGraph.IsHeap`), homomorphisms
(`PointerGraph.IsHom`), satisfaction of a constraint (`PointerGraph.Satisfies`), and
satisfiability and implication over a class of graphs, together with the implication problem
(`PointerGraph.SatisfiableOver`, `PointerGraph.ImpliesOver`, `PointerGraph.implicationProblem`).
The wanted statement `PointerGraph.regularGraphConstraints_spec` records the page's
specification of these notions over an arbitrary class `C` of graphs and over the class of heaps.

A class of graphs is a predicate on `PointerGraph`. The node type of a graph is a finite type in
`Type`. Every finite graph is isomorphic to one on `Fin n`, so this loses no graph.

## References

- V. Kuncak and M. Rinard, *Existential Heap Abstraction Entailment Is Undecidable*, Static
  Analysis (SAS 2003), LNCS 2694, Springer, 2003, pp. 418–438, Section 2, Definitions 1, 2 and
  4–7, and Section 2.4.
- V. Kuncak and M. Rinard, *Typestate Checking and Regular Graph Constraints*, technical report,
  arXiv:cs/0408014v1, 2004.
-/

@[expose] public section

namespace Cslib.StaticAnalysis

/-- **Graph** (Kuncak and Rinard, SAS 2003, Definition 1). A graph
`G = ⟨V, s₁, s₂, null, root⟩` has a finite set `V` of nodes, two edge relations
`s₁, s₂ ⊆ V × V` (two pointer fields), and distinct constants `root, null ∈ V`. For each
`i ∈ {1, 2}`, `⟨null, x⟩ ∈ sᵢ` holds iff `x = null`. -/
structure PointerGraph where
  /-- The nodes of the graph. -/
  V : Type
  /-- The set of nodes is finite. -/
  [finite : Finite V]
  /-- The edges of the first pointer field. -/
  s₁ : V → V → Prop
  /-- The edges of the second pointer field. -/
  s₂ : V → V → Prop
  /-- The `null` node. -/
  null : V
  /-- The `root` node. -/
  root : V
  /-- `root` and `null` are distinct. -/
  root_ne_null : root ≠ null
  /-- The only `s₁`-edge out of `null` is the loop at `null`. -/
  s₁_null_iff : ∀ x, s₁ null x ↔ x = null
  /-- The only `s₂`-edge out of `null` is the loop at `null`. -/
  s₂_null_iff : ∀ x, s₂ null x ↔ x = null

attribute [instance] PointerGraph.finite

namespace PointerGraph

/-- **Heap** (Kuncak and Rinard, SAS 2003, Definition 2). A graph is a heap if `s₁` and `s₂` are
total functions, so each node has exactly one `s₁`-successor and exactly one `s₂`-successor,
and every node other than `null` is reachable from `root` along edges of `s₁` or `s₂`. -/
structure IsHeap (G : PointerGraph) : Prop where
  /-- `s₁` is a total function. -/
  s₁_total : ∀ x, ∃! y, G.s₁ x y
  /-- `s₂` is a total function. -/
  s₂_total : ∀ x, ∃! y, G.s₂ x y
  /-- Every node other than `null` is reachable from `root`. -/
  reachable : ∀ x, x ≠ G.null → Relation.ReflTransGen (fun a b ↦ G.s₁ a b ∨ G.s₂ a b) G.root x

/-- **Homomorphism** (Kuncak and Rinard, SAS 2003, Definition 5). A map `h : V → V'` is a
homomorphism from `G` to `G'` if it maps each `sᵢ`-edge `⟨x, y⟩` to an `s'ᵢ`-edge
`⟨h x, h y⟩` for `i ∈ {1, 2}`, `h x = root'` iff `x = root`, and `h x = null'` iff
`x = null`. -/
structure IsHom (G G' : PointerGraph) (h : G.V → G'.V) : Prop where
  /-- `h` maps `s₁`-edges to `s'₁`-edges. -/
  map_s₁ : ∀ x y, G.s₁ x y → G'.s₁ (h x) (h y)
  /-- `h` maps `s₂`-edges to `s'₂`-edges. -/
  map_s₂ : ∀ x y, G.s₂ x y → G'.s₂ (h x) (h y)
  /-- `h` sends exactly `root` to `root'`. -/
  eq_root_iff : ∀ x, h x = G'.root ↔ x = G.root
  /-- `h` sends exactly `null` to `null'`. -/
  eq_null_iff : ∀ x, h x = G'.null ↔ x = G.null

/-- **Satisfying a regular graph constraint** (Kuncak and Rinard, SAS 2003, Definitions 4 and 5).
`G → G'`: there is a homomorphism from `G` to `G'`. Then `G` satisfies the constraint `G'`. -/
def Satisfies (G G' : PointerGraph) : Prop :=
  ∃ h : G.V → G'.V, IsHom G G' h

/-- **Satisfiability over a class** (Kuncak and Rinard, SAS 2003, Definition 6). The constraint
`G'` is satisfiable over the class `C` of graphs if `H → G'` for some graph `H` in `C`. -/
def SatisfiableOver (C : PointerGraph → Prop) (G' : PointerGraph) : Prop :=
  ∃ H, C H ∧ Satisfies H G'

/-- **Implication over a class** (Kuncak and Rinard, SAS 2003, Definition 7). The constraint `G₁`
implies `G₂` over the class `C` of graphs if every graph `H` in `C` with `H → G₁` satisfies
`H → G₂`. -/
def ImpliesOver (C : PointerGraph → Prop) (G₁ G₂ : PointerGraph) : Prop :=
  ∀ H, C H → Satisfies H G₁ → Satisfies H G₂

/-- **The implication problem over a class** (Kuncak and Rinard, SAS 2003, Definition 7). It asks,
given finite graphs `G₁` and `G₂`, whether `G₁` implies `G₂` over the class `C`; its yes-instances
are the pairs `(G₁, G₂)` with `ImpliesOver C G₁ G₂`. -/
def implicationProblem (C : PointerGraph → Prop) : Set (PointerGraph × PointerGraph) :=
  {p | ImpliesOver C p.1 p.2}

/-- **Regular graph constraints over heaps.** Let `C` be any class of finite graphs
`⟨V, s₁, s₂, null, root⟩` with distinct `root` and `null` and with `⟨null, x⟩ ∈ sᵢ` iff
`x = null`. Then, for finite graphs `G`, `G'`, `G₁` and `G₂`:
* `G` satisfies the constraint `G'` (`G → G'`) iff some map `h : V → V'` sends every
  `sᵢ`-edge `⟨x, y⟩` to an `s'ᵢ`-edge `⟨h x, h y⟩` for `i ∈ {1, 2}`, with `h x = root'` iff
  `x = root` and `h x = null'` iff `x = null`;
* `G` is a heap iff `s₁` and `s₂` are total functions and every node other than `null` is
  reachable from `root`;
* `G'` is satisfiable over `C` iff `H → G'` for some `H` in `C`;
* `(G₁, G₂)` is a yes-instance of the implication problem over `C` iff every `H` in `C` with
  `H → G₁` satisfies `H → G₂`;
* in particular, for the class of heaps, `G'` is satisfiable over heaps iff some heap `H` has
  `H → G'`, and `(G₁, G₂)` is a yes-instance of the implication problem over heaps iff every
  heap `H` with `H → G₁` satisfies `H → G₂`.

This is the specification of Kuncak and Rinard, *Existential Heap Abstraction Entailment Is
Undecidable*, SAS 2003, Section 2, Definitions 1, 2 and 4–7, and Section 2.4 (satisfiability
over heaps); see also their technical report *Typestate Checking and Regular Graph
Constraints*, arXiv:cs/0408014v1. -/
theorem_wanted regularGraphConstraints_spec (C : PointerGraph → Prop)
    (G G' G₁ G₂ : PointerGraph) :
    (Satisfies G G' ↔ ∃ h : G.V → G'.V,
      (∀ x y, G.s₁ x y → G'.s₁ (h x) (h y)) ∧ (∀ x y, G.s₂ x y → G'.s₂ (h x) (h y)) ∧
        (∀ x, h x = G'.root ↔ x = G.root) ∧ (∀ x, h x = G'.null ↔ x = G.null)) ∧
    (IsHeap G ↔ (∀ x, ∃! y, G.s₁ x y) ∧ (∀ x, ∃! y, G.s₂ x y) ∧
      ∀ x, x ≠ G.null → Relation.ReflTransGen (fun a b ↦ G.s₁ a b ∨ G.s₂ a b) G.root x) ∧
    (SatisfiableOver C G' ↔ ∃ H, C H ∧ Satisfies H G') ∧
    ((G₁, G₂) ∈ implicationProblem C ↔ ∀ H, C H → Satisfies H G₁ → Satisfies H G₂) ∧
    (SatisfiableOver IsHeap G' ↔ ∃ H, IsHeap H ∧ Satisfies H G') ∧
    ((G₁, G₂) ∈ implicationProblem IsHeap ↔
      ∀ H, IsHeap H → Satisfies H G₁ → Satisfies H G₂)

end PointerGraph

end Cslib.StaticAnalysis
