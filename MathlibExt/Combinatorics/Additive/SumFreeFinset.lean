/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import MathlibExt.Combinatorics.Additive.DistinctLinkGraph

/-!
# Sum-free finite sets of natural numbers

This module gives the sum-free predicate for finite subsets of the natural numbers as an
abbreviation of `MetaMathlibExt.IsSumFreeSet` for the underlying set, so `IsSumFree s` is
`MetaMathlibExt.IsSumFreeSet (s : Set ℕ)` by definition and every result about that predicate
applies.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GreenProblem1LargeSumFreeWanted

/-- **Sum-free sets of natural numbers.** A finite set $S$ of natural numbers is sum-free if
$x + y \notin S$ for all $x, y \in S$, where $x = y$ is allowed.

Source: [GREEN-001]; Benjamin Bedert, Large sum-free subsets of sets of integers via L¹-estimates
for trigonometric series, arXiv:2502.08624v1, abstract, https://arxiv.org/abs/2502.08624v1. -/
abbrev IsSumFree (s : Finset ℕ) : Prop :=
  MetaMathlibExt.IsSumFreeSet (s : Set ℕ)

end MathlibExt.Combinatorics.GreenProblem1LargeSumFreeWanted
