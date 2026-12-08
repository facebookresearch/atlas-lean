/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sidon subsets of sets with few representations (Erdős Problem 772)

Erdős Problem 772: let `k ≥ 1` and let `H_k(n)` be the maximal `r` such that every `A ⊂ ℕ` with `|A|
= n` and `‖1_A ∗ 1_A‖_∞ ≤ k` contains a Sidon set of size at least `r`. Is it true that `H_k(n) /
n^{1/2} → ∞`? Or even `H_k(n) > n^{1/2 + c}` for some constant `c > 0`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Additive.RepresentationCount
public import MathlibExt.Combinatorics.Additive.Sidon
public import MathlibExt.Combinatorics.Additive.SidonSubsetBoundedRepresentations

@[expose] public section

namespace MathlibExt.NumberTheory.SidonSubsetBoundedRepresentationsErdosProblem772Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #772, https://www.erdosproblems.com/772 (status
PROVED). UnsolvedMath record UM-30007026 (`EP-772`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`1_A ∗ 1_A (m)` counts ordered pairs, as a convolution (`MathlibExt`'s
`AdditiveCombinatorics.orderedRepresentationCount`). Sidon is `MathlibExt`'s `Set.IsSidon`. Both
questions are stated without the `sSup` defining `H_k(n)`: `H_k(n) / √n → ∞` is 'for every `C` and
all large `n`, every admissible `A` has a Sidon subset of size `≥ C √n`', and `H_k(n) > n^{1/2 + c}`
is 'for all large `n`, every admissible `A` has a Sidon subset of size `> n^{1/2 + c}`' (the
question is asymptotic; at `n = 1` the strict inequality fails). For `k = 1` no `A` with two or more
elements is admissible, so that case is vacuous. Compared with the formal-conjectures statement
`ErdosProblems/772.lean` (equivalent; no code imported).
-/


end MathlibExt.NumberTheory.SidonSubsetBoundedRepresentationsErdosProblem772Wanted
