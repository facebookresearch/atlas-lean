/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.JosephusEliminationGrundy
public import MathlibExt.Combinatorics.Enumerative.JosephusFunction
public import MathlibExt.Combinatorics.MaximumNimFloorIterate
public import MathlibExt.Combinatorics.MaximumNimFloorReduction
public import MathlibExt.Combinatorics.MaximumNimIterates
public import MathlibExt.Combinatorics.MaximumNimGrundyPPositions
public import MathlibExt.Combinatorics.MaximumNimJosephus
public import MathlibExt.Combinatorics.MaximumNimJosephusZero
public import MathlibExt.GameTheory.SpragueGrundy
public import MathlibExt.Combinatorics.MaximumNimFloorNonmultiple
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
public import MathlibExt.Combinatorics.MaximumNimFloorDecomposition
public import MathlibExt.Combinatorics.MaximumNimLogBounds
public import MathlibExt.Combinatorics.MaximumNimJosephusLogBounds


namespace MetaMathlibExt

@[expose] public section

-- The minimum excludant `maximumNimMex`, the Maximum Nim Grundy numbers `maximumNimGrundy`, their
-- characterization and recursive formula `maximumNimMex_eq_iff` and `maximumNimGrundy_eq`, and the
-- values `maximumNimGrundy_div_two_five`, `maximumNimGrundy_div_two_four` and
-- `maximumNimGrundy_div_two_three` for the halving rule are in
-- `MathlibExt.Combinatorics.MaximumNimJosephus`, which this module imports.

-- `maximumNimGame` and `maximumNimGame_isP_iff` are in
-- `MathlibExt.Combinatorics.MaximumNimGrundyPPositions`, which this module publicly imports.

-- `maximumNimH` and `maximumNimH_iterate_bounds` are in
-- `MathlibExt.Combinatorics.MaximumNimJosephus`, which this module publicly imports.

/-- **The value $h_3(0) = 1$ of the Maximum Nim map.** For the map
$h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers, we have $h_3(0) = 1$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Definition 3.1. -/
public theorem maximumNimH_three_zero : maximumNimH 3 0 = 1 := by
  decide

/-- **The value $h_3(2) = 4$ of the Maximum Nim map.** For the map
$h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers, we have $h_3(2) = 4$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Definition 3.1. -/
public theorem maximumNimH_three_two : maximumNimH 3 2 = 4 := by
  decide

-- The elimination simulator, its examples and API are proved in
-- `MathlibExt.Combinatorics.JosephusEliminationGrundy`, which this module publicly imports.

-- `maximumNimGrundy_eq_zero_iff_isP` is proved in
-- `MathlibExt.Combinatorics.MaximumNimGrundyPPositions`, which this module publicly imports.

-- Lemma 1(i) and (ii) are proved in `MathlibExt.Combinatorics.MaximumNimJosephus`,
-- which this module publicly imports.

-- Lemma 2 (`integers-2024-G5-lem-2`), the floor identity for non-multiples of `k`, is proved as
-- `maximumNim_sub_div_sub_one_eq` in `MathlibExt.Combinatorics.MaximumNimJosephus`, which this
-- module imports.

-- The Grundy number at positive multiples of `k`, `G(x) = x / k`, is proved as
-- `maximumNimGrundy_div_eq_of_dvd` in `MathlibExt.Combinatorics.MaximumNimJosephus`, which this
-- module imports.

-- `maximumNimGrundy_eq_F_of_not_dvd` is proved in
-- `MathlibExt.Combinatorics.MaximumNimFloorNonmultiple`, which this module publicly imports.

-- Lemma 4(ii) is proved as `maximumNim_not_dvd_mul_sub_of_ne` in
-- `MathlibExt.Combinatorics.MaximumNimJosephus`, which this module publicly imports.


-- Lemma 5(ii.2) and (ii.3) are proved in `MathlibExt.Combinatorics.MaximumNimFloorIterate`,
-- which this module publicly imports.

-- Theorem 2 is proved in `MathlibExt.Combinatorics.JosephusEliminationGrundy`, which this
-- module publicly imports.

/-- **Josephus survivor via the shifted iteration.** Let $k \ge 2$ and $n \ge 2$ be natural
numbers, let $h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ for natural numbers $x$, and write
$h_k^p$ for the $p$-th iterate of $h_k$. Then there is a natural number $p \ge 1$ with
$h_k^{p-1}(k-1) < n(k-1) \le h_k^p(k-1)$ and $J_k(n) = nk - h_k^p(k-1)$, where $J_k$ is the
Josephus function for elimination step $k$.

The hypothesis $n \ge 2$ is needed: for $n = 1$ every $p \ge 1$ has
$h_k^{p-1}(k-1) \ge k - 1 = n(k-1)$, so no such $p$ exists.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Corollary 1 (`integers-2024-G5-cor-1`). -/
public theorem_wanted josephus_eq_mul_sub_iterate_maximumNimH_pred (k n : ℕ)
    (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∃ p, 1 ≤ p ∧
      Nat.iterate (maximumNimH k) (p - 1) (k - 1) < n * (k - 1) ∧
      n * (k - 1) ≤ Nat.iterate (maximumNimH k) p (k - 1) ∧
      josephus k n = n * k - Nat.iterate (maximumNimH k) p (k - 1)


-- The logarithmic bounds on the Josephus iteration count are proved in
-- `MathlibExt.Combinatorics.MaximumNimJosephusLogBounds`, which this module publicly imports.

end

end MetaMathlibExt
