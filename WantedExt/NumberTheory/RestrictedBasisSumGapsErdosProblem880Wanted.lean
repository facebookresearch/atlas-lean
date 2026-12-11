/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880
public import Mathlib.Order.CompletePartialOrder
public import MathlibExt.Combinatorics.Additive.Basis
public import MathlibExt.Combinatorics.Additive.UpperDensitySumsetPartition
public import MathlibExt.Combinatorics.SumsetPartitionErdosProblem741

/-!
# Gaps between sums of distinct elements of a basis (Erdős Problem 880)

The restricted sums, statement, and refutation are re-exported from
`MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880`. This module retains the
legacy inclusive bounded-gaps predicate.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880Wanted

/-- Deprecated: this entry's earlier local bounded-gaps predicate, kept with its original body.
The statement above now uses Erdős Problem 741's `HasBoundedGaps`, which is equivalent to it on
every set (`C ↦ C + 1`). -/
@[deprecated "Use `SumsetPartitionErdosProblem741Wanted.HasBoundedGaps` instead."
  (since := "2026-10-23")]
def HasBoundedGaps (B : Set ℕ) : Prop :=
  ∃ C : ℕ, ∀ x : ℕ, ∃ b ∈ B, x ≤ b ∧ b ≤ x + C

end MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880Wanted
