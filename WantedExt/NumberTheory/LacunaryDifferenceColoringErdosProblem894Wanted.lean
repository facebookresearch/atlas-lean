/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Chromatic number of lacunary Cayley graphs on the integers (Erdős Problem 894)

Erdős Problem 894: let `A = {n_1 < n_2 < ⋯} ⊂ ℕ` be lacunary (some `ε > 0` has `n_{k+1} ≥ (1 + ε)
n_k` for all `k`). Must there exist a finite coloring of `ℕ` with no monochromatic solutions to `a -
b ∈ A`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894

@[expose] public section

namespace MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #894, https://www.erdosproblems.com/894 (status
PROVED). UnsolvedMath record UM-30007072 (`EP-894`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The `n_k` are positive (a zero term would forbid `a = b` and make the question false), and `n_{k+1}
≥ (1 + ε) n_k` makes the sequence strictly increasing. A monochromatic solution is `b` and `b + n_k`
of the same color. Compared with the formal-conjectures statement `ErdosProblems/894.lean`
(formal-conjectures' `IsLacunary` asks for the ratio bound only eventually, the same for increasing
positive sequences; no code imported).
-/

end MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894Wanted
