/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1098.lean` (Formal Conjectures):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: `adjCharacterisation`, `centreFiniteIndexIff` and `cliqueFreeIndexBound`, from
`nonCommutingGraph_adj`, `erdos_1098.variants.center_finiteIndex` and
`erdos_1098.variants.upper_bound`.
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
public import MathlibExt.GroupTheory.ErdosProblem1098

@[expose] public section

namespace MathlibExt.GroupTheory.ErdosProblem1098Wanted

/-! Source record `FC-ErdosProblem1098`, ported from FormalConjectures
`ErdosProblems/1098.lean` (`def nonCommutingGraph`, `theorem
nonCommutingGraph_adj`, `erdos_1098`, `center_finiteIndex`, `upper_bound`)
and checked against erdosproblems.com/1098. The historical question is
preserved as `uniformCliqueBound` (established); the adjacency
characterisation, the centre-index characterisation, and the index
clique-free bound are unregistered companions. Status: resolved true
(Neumann [Ne76]; formalized in Lean).

[Ne76] B. H. Neumann, *A problem of Paul Erdös on groups*, J. Austral. Math. Soc. Ser. A 21
(1976), no. 4, 467–472, https://doi.org/10.1017/S1446788700019303 -/

/-- The adjacency unfolding (companion). -/
def adjCharacterisation : Prop :=
  ∀ (G : Type*) [Group G] (g h : G),
    (nonCommutingGraph G).Adj g h ↔ g * h ≠ h * g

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

end MathlibExt.GroupTheory.ErdosProblem1098Wanted
