/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Edges on pentagons in graphs above the Turán threshold (Erdős Problem 608)

Erdős Problem 608: let `G` be a graph with `n` vertices and more than `n²/4` edges. Are there at
least `(2/9) n²` edges of `G` which are contained in a `C₅`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608

@[expose] public section

namespace MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #608, https://www.erdosproblems.com/608 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006950 (`EP-608`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

An edge is contained in a `C₅` when it is an edge of a closed walk of length `5` that is a cycle
(`Walk.IsCycle`). Graphs are on `Fin n`; `n²/4` and `(2/9) n²` are real numbers. The claim is
required only for all large `n` (weaker than for every `n`, so its refutation is stronger): for
small `n` it fails for a trivial reason (for `n = 3` the triangle has `3 > 9/4` edges and no `C₅`).
-/

end MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608Wanted
