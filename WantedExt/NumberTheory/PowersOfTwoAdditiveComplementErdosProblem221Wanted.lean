/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A thin additive complement of the powers of two (Erdős Problem 221)

Erdős Problem 221: is there `A ⊆ ℕ` with `|A ∩ {1, …, N}| ≪ N / log N` for all large `N` such that
every large integer is `2^k + a` with `k ≥ 0` and `a ∈ A`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Combinatorics.Additive.PowersOfTwoComplement

@[expose] public section

namespace MathlibExt.NumberTheory.PowersOfTwoAdditiveComplementErdosProblem221Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #221, https://www.erdosproblems.com/221 (status PROVED
(LEAN)). UnsolvedMath record UM-30006774 (`EP-221`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`≪ N / log N` is a constant `C` with `|A ∩ [1, N]| ≤ C N / log N` for all large `N`. Compared with
the formal-conjectures statement `ErdosProblems/221.lean` (equivalent; no code imported).
-/



end MathlibExt.NumberTheory.PowersOfTwoAdditiveComplementErdosProblem221Wanted
