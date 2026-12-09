/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LevelRookLevelFactorization
public import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactorization
public import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactors
public import MathlibExt.Combinatorics.Enumerative.RookNumberFactorization
public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
public import MathlibExt.Combinatorics.Enumerative.TwoRookBlockCancellation

/-!
# Weighted file placements on singleton boards

This compatibility module re-exports results from Kenny Barrese, *Weighted File Placements on
Singleton Boards*, INTEGERS 24 (2024), Article A58.

A Ferrers board is given by its weakly increasing list of column heights
`b = [b_1, …, b_n]`; cells are pairs `(column, row)`, both `0`-indexed, so column `i` holds
the rows `0, …, b_{i+1} - 1` and row `r` lies in level `r / m`. Polynomial identities are
stated for every integer `x`, which is equivalent for polynomials over `ℤ`.
-/
