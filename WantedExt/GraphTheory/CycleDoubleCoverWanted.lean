/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Cycle Double Cover Conjecture: every finite bridgeless simple
graph has a family of cycles covering each edge exactly twice.
Bridgelessness is the canonical `SimpleGraph.IsBridgeless`
(`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`); cycles are closed walks satisfying
`Walk.IsCycle`, with edge membership via `Walk.edgeSet`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.SimpleGraph.Bridgeless
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GraphTheory.CycleDoubleCoverWanted

universe u

/-- Having a cycle double cover: there is an indexed family of closed walks, each a genuine cycle,
such that every graph edge lies in the edge sets of exactly two family members. -/
def HasCycleDoubleCover {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type u) (W : ι → Σ u, G.Walk u u),
    (∀ i, (W i).2.IsCycle) ∧
      ∀ e ∈ G.edgeSet, Set.ncard {i : ι | e ∈ (W i).2.edgeSet} = 2

/-- Cycle double cover conjecture: every finite bridgeless simple graph has a family of cycles
covering each edge exactly twice. -/
def conjecture : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    G.IsBridgeless →
      HasCycleDoubleCover G

/--
`conjecture` in full, as a statement: every finite bridgeless simple graph has an indexed family of
cycles in which each edge lies in exactly two (`HasCycleDoubleCover`).

Zhang (2012, Section 1.1) calls it "one of the most well-known open problems in graph theory" and
reports that Szekeres (1973, p. 374) presented it as an "open question" for cubic graphs and that
Seymour (1979, Conjecture 3.3) stated it for all bridgeless graphs. Oum's exposition
(arXiv:2607.16356v3, August 2026, unrefereed) writes in its abstract: "In July 2026, OpenAI
announced a proof." Geelen's notes (arXiv:2607.15399, July 2026, unrefereed) call themselves, in
their abstract, "my attempt to clarify, to myself, the OpenAI proof of the Cycle Double Cover
Conjecture".

Source: G. Szekeres, Polyhedral decompositions of cubic graphs, Bull. Austral. Math. Soc. 8 (1973),
no. 3, 367–387, https://doi.org/10.1017/S0004972700042660; P. D. Seymour, Sums of circuits, in Graph
Theory and Related Topics (J. A. Bondy and U. S. R. Murty, eds.), Academic Press, 1979, 341–355;
C.-Q. Zhang, Circuit Double Cover of Graphs, London Math. Soc. Lecture Note Ser. 399, Cambridge
University Press, 2012, https://doi.org/10.1017/CBO9780511863158, Section 1.1; J. Geelen, OpenAI's
proof of the Cycle Double Cover Theorem, arXiv:2607.15399 (2026), abstract; S. Oum, A proof of the
cycle double cover conjecture by OpenAI: An exposition, arXiv:2607.16356v3 (2026), abstract.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.CycleDoubleCoverWanted
