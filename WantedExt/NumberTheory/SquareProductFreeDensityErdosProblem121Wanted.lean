/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Large sets with no square product of k distinct elements (Erdős Problem 121)

Erdős Problem 121: let `F_k(N)` be the size of the largest `A ⊆ {1, …, N}` such that the product of
no `k` distinct elements of `A` is a square. Is `F_5(N) = (1 - o(1)) N`? More generally, is
`F_{2k+1}(N) = (1 - o(1)) N`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121

@[expose] public section

namespace MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #121, https://www.erdosproblems.com/121 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006731 (`EP-121`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`(1 - o(1)) N` is asymptotic equivalence with `N`. The general question is read for every odd size
`2k + 1 ≥ 5`, as a universal statement over `k ≥ 2` (`F_3(N) = (1 - o(1)) N` is a theorem of Erdős,
Sárközy and Sós); its refutation already follows from the first question at `k = 2`. A third target
records Tao's quantitative answer for every odd size `2k + 1 ≥ 5`, which is stronger than both
refutations. Compared with the formal-conjectures statement `ErdosProblems/121.lean` (the first
target is `erdos_121`, the second is `erdos_121.variants.odd` with `k ≥ 2`, the third is
`erdos_121.variants.tao` at the odd sizes; no code imported).
-/

open Filter Asymptotics

end MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121Wanted
