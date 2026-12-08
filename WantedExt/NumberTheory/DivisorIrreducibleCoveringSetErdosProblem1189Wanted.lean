/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Divisors forming irreducible covering sets (Erdős Problem 1189)

Erdős Problem 1189: call a set of distinct integers `1 < n₁ < ⋯ < n_k` a covering set if there is
a choice of `a_i (mod n_i)` for `1 ≤ i ≤ k` such that every integer satisfies at least one of
these congruences. A set is an irreducible covering set if no proper subset is a covering set. How
many irreducible covering sets of size `k` are there? What is the minimum and maximum that `n_k`
can be? Determine or estimate `max ∑ 1/n_i`, where the maximum ranges over all irreducible
covering sets of size `k`. Are there infinitely many `n` such that the divisors of `n` (which are
`> 1`) form an irreducible covering set?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.CoveringSystem
public import MathlibExt.NumberTheory.CoveringSystem.IrreducibleDivisorSet

@[expose] public section

namespace MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1189, https://www.erdosproblems.com/1189 (status
OPEN). UnsolvedMath record UM-30007230 (`EP-1189`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A covering set is a finite set `S` of naturals `> 1` with residues `a n`, `n ∈ S`, such that the
classes `(a n, n)` form an `Int.IsCoveringSystem` (MathlibExt). The divisors `> 1` of `n` are
`n.divisors.erase 1`. The predicates, the statement of the last question and its proof are
in `MathlibExt.NumberTheory.CoveringSystem.IrreducibleDivisorSet` and are re-exported here.
The other questions ask for counts and estimates with no conjectured value.
Formal Conjectures has no statement of this problem.
-/


end MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted
