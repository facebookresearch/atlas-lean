/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Edges outside monochromatic triangles (Erdős Problem 639)

Erdős Problem 639: is it true that if the edges of `K_n` are `2`-coloured then there are at most
`n²/4` many edges which do not occur in a monochromatic triangle?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Combinatorics.SimpleGraph.MonochromaticTriangleUncoveredEdges

@[expose] public section

namespace MathlibExt.GraphTheory.MonochromaticTriangleUncoveredEdgesErdosProblem639Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #639, https://www.erdosproblems.com/639 (status PROVED
(LEAN)). UnsolvedMath record UM-30006963 (`EP-639`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The page states the question without a range of `n`, but the bound fails for `3 ≤ n ≤ 6` (by Keevash
and Sudakov the maximum is `C(n, 2)` for `n ≤ 5` and `10` for `n = 6`), so the statement is
formalized for `n ≥ 7`, the range of their theorem. Colourings are functions `Sym2 (Fin n) → Fin 2`;
`n²/4` is `⌊n²/4⌋` in `ℕ`, the same bound for an integer count. Compared with the formal-conjectures
statement `ErdosProblems/639.lean` (the formal-conjectures statement is for all large `n`, implied
by this one; no code imported).
-/

end MathlibExt.GraphTheory.MonochromaticTriangleUncoveredEdgesErdosProblem639Wanted
