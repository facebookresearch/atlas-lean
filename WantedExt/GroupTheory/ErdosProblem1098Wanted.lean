/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1098
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Center
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.ErdosProblem1098Wanted

/-! Source record `FC-ErdosProblem1098`, ported from FormalConjectures
`ErdosProblems/1098.lean` (`def nonCommutingGraph`, `theorem
nonCommutingGraph_adj`, `erdos_1098`, `center_finiteIndex`, `upper_bound`)
and checked against erdosproblems.com/1098. The historical question is
preserved as `uniformCliqueBound` (established); the adjacency
characterisation, the centre-index characterisation, and the index
clique-free bound are unregistered companions. Status: resolved true
(Neumann [Ne76]; formalized in Lean). -/

/-- The non-commuting graph of a group. -/
def nonCommutingGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj g h := g * h ≠ h * g
  symm.symm := fun _ _ h => h.symm

/-- The adjacency unfolding (companion). -/
def adjCharacterisation : Prop :=
  ∀ (G : Type*) [Group G] (g h : G),
    (nonCommutingGraph G).Adj g h ↔ g * h ≠ h * g

/-- Neumann's theorem: no infinite clique forces a uniform finite clique
bound (established). -/
def uniformCliqueBound : Prop :=
  ∀ (G : Type*) [Group G],
    (∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) →
      ∃ n : ℕ, ∀ s : Finset G, (nonCommutingGraph G).IsClique (s : Set G) →
        s.card ≤ n

/-- No infinite clique iff the centre has finite index (companion,
established). -/
def centreFiniteIndexIff : Prop :=
  ∀ (G : Type*) [Group G],
    (∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) ↔
      (Subgroup.center G).FiniteIndex

/-- A centre of index `n` forbids cliques on `n + 1` vertices (companion,
established). -/
def cliqueFreeIndexBound : Prop :=
  ∀ (G : Type*) [Group G] [(Subgroup.center G).FiniteIndex],
    (nonCommutingGraph G).CliqueFree ((Subgroup.center G).index + 1)

/--
Resolved true: Neumann proved that the non-commuting graph has no infinite clique iff the centre
has finite index n, and that cliques then have at most n vertices. uniformCliqueBound (no
infinite clique implies a uniform finite clique bound) follows directly, with the same
quantifiers, scope (an arbitrary group) and polarity as the source question. This records
external mathematics; no external Lean proof was replayed or imported by this migration. Source:
Erdos Problems #1098, https://www.erdosproblems.com/1098; formal-conjectures
ErdosProblems/1098.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1098.lean.
Moved from `OpenConjectures/GroupTheory/ErdosProblem1098`.
-/
public theorem_wanted uniformCliqueBound_holds : uniformCliqueBound

end MathlibExt.GroupTheory.ErdosProblem1098Wanted
