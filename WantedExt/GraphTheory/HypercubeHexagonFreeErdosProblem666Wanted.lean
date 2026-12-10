/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hexagon-free subgraphs of the hypercube (Erdős Problem 666)

Erdős Problem 666: let `Q_n` be the `n`-dimensional hypercube graph (`2^n` vertices, `n 2^{n-1}`
edges). Is it true that, for every `ε > 0`, if `n` is sufficiently large, every subgraph of `Q_n`
with `≥ ε n 2^{n-1}` many edges contains a `C₆`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal

@[expose] public section

namespace MathlibExt.GraphTheory.HypercubeHexagonFreeErdosProblem666Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #666, https://www.erdosproblems.com/666 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006975 (`EP-666`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`Q_n` is MathlibExt's `SimpleGraph.hypercubeGraph n` on `Fin n → Bool` (adjacent iff the vertices
differ in exactly one coordinate). A subgraph is `H ≤ Q_n` (spanning; isolated vertices do not
matter); "contains a `C₆`" is `cycleGraph 6 ⊑ H`. Compared with the formal-conjectures statement
`ErdosProblems/666.lean` (equivalent; no code imported).
-/

end MathlibExt.GraphTheory.HypercubeHexagonFreeErdosProblem666Wanted
