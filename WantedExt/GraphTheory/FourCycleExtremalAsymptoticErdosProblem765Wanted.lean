/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Asymptotics of the extremal number of the `4`-cycle (Erdős Problem 765)

Erdős Problem 765: give an asymptotic formula for `ex(n; C₄)`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import MathlibExt.GraphTheory.FourCycleExtremalAsymptoticErdosProblem765

@[expose] public section

namespace MathlibExt.GraphTheory.FourCycleExtremalAsymptoticErdosProblem765Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #765, https://www.erdosproblems.com/765 (status SOLVED
(LEAN)). UnsolvedMath record UM-30007023 (`EP-765`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`ex(n; C₄)` is Mathlib's `SimpleGraph.extremalNumber n (cycleGraph 4)`, the largest number of edges
of a graph on `n` vertices with no copy of `C₄`. The asymptotic formula is the one
erdosproblems.com/765 states, `ex(n; C₄) ∼ n^{3/2} / 2`. The small values and the projective-plane
values, not the asymptotic, are proved in
`MathlibExt.Combinatorics.SimpleGraph.FourCycleExtremalValues` and
`MathlibExt.Combinatorics.SimpleGraph.FourCycleProjectivePlaneExtremal`. Compared with the
formal-conjectures statement `ErdosProblems/765.lean` (equivalent; no code imported).
-/



end MathlibExt.GraphTheory.FourCycleExtremalAsymptoticErdosProblem765Wanted
