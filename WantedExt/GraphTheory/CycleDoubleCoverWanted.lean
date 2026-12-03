/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Cycle Double Cover Conjecture [GRAPH-029]: every finite bridgeless simple
graph has a family of cycles covering each edge exactly twice. Open since
the 1970s. Bridgelessness is the canonical `SimpleGraph.IsBridgeless`
(`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`); cycles are closed walks satisfying
`Walk.IsCycle`, with edge membership via `Walk.edgeSet`.
(A proof was announced in July 2026 and exposited by Oum,
arXiv:2607.16356v3, but is not peer-reviewed, so the entry stays open with
the claim recorded as a result reference.)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.SimpleGraph.Bridgeless
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GraphTheory.CycleDoubleCoverWanted

universe u

/-! Source record `GRAPH-029__1416`. -/

/-- Having a cycle double cover ([GRAPH-029]): there is an indexed family of
closed walks, each a genuine cycle, such that every graph edge lies in the
edge sets of exactly two family members. -/
def HasCycleDoubleCover {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type u) (W : ι → Σ u, G.Walk u u),
    (∀ i, (W i).2.IsCycle) ∧
      ∀ e ∈ G.edgeSet, Set.ncard {i : ι | e ∈ (W i).2.edgeSet} = 2

/-- Cycle double cover conjecture ([GRAPH-029]): every finite bridgeless
simple graph has a family of cycles covering each edge exactly twice. -/
def conjecture : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    G.IsBridgeless →
      HasCycleDoubleCover G

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed. Repo target: every finite
bridgeless SimpleGraph has an indexed family of Walk.IsCycle cycles covering each edge exactly
twice. Multigraph theorem (cycles = minimal nonempty even edge sets) specializes to simple
graphs, where circuits are exactly vertex-simple cycles of length >=3; edgeless graph uses the
empty family. No hypothesis gap. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: J. Geelen, "OpenAI's proof of the Cycle Double
Cover Theorem", arXiv:2607.15399, https://arxiv.org/abs/2607.15399; S. Oum, "A proof of the
cycle double cover conjecture by OpenAI: An exposition", arXiv:2607.16356,
https://arxiv.org/abs/2607.16356. Moved from `OpenConjectures/GraphTheory/CycleDoubleCover`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.CycleDoubleCoverWanted
