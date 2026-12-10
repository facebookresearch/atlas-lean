/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rearranging small sets for distinct partial sums

Statements from Noah Kravitz, "Rearranging Small Sets
for Distinct Partial Sums", *INTEGERS* 24 (2024), Article
A113 (<https://math.colgate.edu/~integers/vol24.html>).

An ordering `a₁, …, aₖ` of a finite set is *valid* if
its partial sums `a₁, a₁ + a₂, …, a₁ + ⋯ + aₖ` are
pairwise distinct. The empty partial sum `0` is not
counted: with it counted, `{6, 1, -7}` already has no
such ordering (exhaustive check), contradicting
Theorem 2; the form stated was verified by exhaustive
search on hundreds of small sets.

Theorem 1's bound `|A| ≤ log p / log log p` is read from
the journal PDF.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.DistinctPartialSumsOrdering
public import MathlibExt.Combinatorics.DistinctPartialSumsZMod
public import MathlibExt.Combinatorics.LevRectification
