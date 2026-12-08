/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Reciprocal sums of sets with distinct subset sums (Erdős Problem 350)

Erdős Problem 350: if `A ⊆ ℕ` is a finite set all of whose subset sums are distinct, is `∑_{n ∈ A}
1/n < 2`?
-/

module

public import MathlibExt.NumberTheory.DistinctSubsetSumsReciprocal

/-!
Source: T. F. Bloom, Erdős Problems, Problem #350, https://www.erdosproblems.com/350 (status PROVED
(LEAN)). UnsolvedMath record UM-30006833 (`EP-350`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Distinct subset sums means that distinct subsets `X ≠ Y` of `A` have distinct sums; this forces `0 ∉
A` (the subsets `∅` and `{0}` have equal sums), so `A` consists of positive integers. Compared with
the formal-conjectures statement `ErdosProblems/350.lean` (equivalent; no code imported).
-/
