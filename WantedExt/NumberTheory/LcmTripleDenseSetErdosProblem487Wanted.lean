/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Least common multiples in sets of positive density (Erdős Problem 487)

Erdős Problem 487: if `A ⊆ ℕ` has positive density, must there be distinct `a, b, c ∈ A` with
`lcm(a, b) = c`?
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Data.Set.Density

@[expose] public section

namespace MathlibExt.NumberTheory.LcmTripleDenseSetErdosProblem487Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #487, https://www.erdosproblems.com/487 (status PROVED
(LEAN)). UnsolvedMath record UM-30006896 (`EP-487`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

"Positive density" is positive natural density, the repository's `Set.HasPosDensity`: the proportion
of `A` in `[0, N)` tends to some `α > 0`. Positive upper density would make the statement false:
Besicovitch's primitive sets (no element divides another, so no such triple) have positive upper
density. Compared with the formal-conjectures statement `ErdosProblems/487.lean` (the same statement
through `Set.HasPosDensity`; no code imported).
-/

/-- Erdős Problem 487: every `A ⊆ ℕ` of positive natural density (`Set.HasPosDensity`) contains
distinct `a, b, c` with `lcm(a, b) = c`. -/
def positiveDensityHasLcmTriple : Prop :=
  ∀ A : Set ℕ, A.HasPosDensity →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Nat.lcm a b = c

/--
**Sets of positive density contain a least common multiple of two of their elements.**
Every set $A$ of natural numbers having a positive natural density (the proportion of $A$ among
$0, 1, \dots, N-1$ converges to some $\alpha > 0$) contains distinct $a, b, c$ with
$\operatorname{lcm}(a, b) = c$.

It asserts the proposition [Erdős Problem 487 (least common multiples in sets of positive
density)](positive-density-has-lcm-triple.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #487, https://www.erdosproblems.com/487 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "This is true, a consequence of the
  positive solution to [447] by Kleitman [Kl71].").
- T. F. Bloom, Erdős Problems, Problem #447, https://www.erdosproblems.com/447.
- D. Kleitman, Collections of subsets containing no two sets and their union, Proceedings of the LA
  Meeting AMS (1971), 153–155.
-/
public theorem_wanted positiveDensityHasLcmTriple_holds : positiveDensityHasLcmTriple

end MathlibExt.NumberTheory.LcmTripleDenseSetErdosProblem487Wanted
