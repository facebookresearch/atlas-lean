/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Haplotyping.PerfectHaplotypeBlocks
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for maximal perfect haplotype blocks

`S₀` is the binary `3 × 4` haplotype matrix with rows `0110`, `1111` and `0101` (sites numbered
from `0`). Its maximal perfect haplotype blocks are `({0, 2}, 0, 1)`, `({0, 1, 2}, 1, 1)`,
`({0, 1}, 1, 2)` and `({1, 2}, 3, 3)`: the tests check that `findBlocks` reports exactly these,
its cost, the positional BWT and divergence arrays behind them, and, through the main theorem,
that these are blocks and that `({1, 2}, 1, 1)`, which is not row-maximal, is not. A ternary
matrix checks a larger alphabet. Boundary cases: fewer than two rows, no sites, two identical
rows (one block spanning every site) and two rows that differ at every site (no block).
-/

set_option autoImplicit false

namespace Cslib.Bioinformatics.Haplotyping.PerfectHaplotypeBlocks.Tests

open Cslib.Bioinformatics.Haplotyping.PerfectHaplotypeBlocks

private def S₀ : Fin 3 → Fin 4 → Fin 2 :=
  ![![0, 1, 1, 0], ![1, 1, 1, 1], ![0, 1, 0, 1]]

-- The blocks reported, site by site.
example : decodeBlocks (findBlocks S₀).ret =
    [({0, 2}, 0, 1), ({0, 1, 2}, 1, 1), ({0, 1}, 1, 2), ({1, 2}, 3, 3)] := by
  decide

-- The positional BWT orders written out with them.
example : (findBlocks S₀).ret.map (fun c => (c.1, c.2.1)) =
    [(0, [0, 2, 1]), (1, [0, 2, 1]), (2, [2, 0, 1]), (3, [0, 2, 1])] := by
  decide

-- `1 + k` units to start, then `σ k + (k - 1) + k + k` units at each site but the last, which has
-- no prefix sums to build, plus one per pop of the stack (five in all): `4 + 3 · 14 + 12 + 5`,
-- within `(σ + 5) k n + 1 = 85`.
example : (findBlocks S₀).time = 63 := by decide

example : (findBlocks S₀).time ≤ (2 + 5) * (3 * 4) + 1 :=
  (maximal_perfect_haplotype_blocks_linear_time S₀).2.2.2.1.2.2

-- The positional BWT and the divergence array of the prefixes ending at site `1`: rows `0` and
-- `2` share the prefix `01` (divergence `0`), and row `1` differs from row `2` at site `0`.
example : pbwtOrder S₀ 2 = [0, 2, 1] := by
  change pbwtOrder S₀ (0 + 1 + 1) = _
  rw [pbwtOrder_succ S₀ (by decide),
    pbwtOrder_succ S₀ (by decide), pbwtOrder_zero]
  decide

example : divergence S₀ 2 = [2, 0, 1] := by
  change divOf S₀ 2 (pbwtOrder S₀ (0 + 1 + 1)) = _
  rw [pbwtOrder_succ S₀ (by decide),
    pbwtOrder_succ S₀ (by decide), pbwtOrder_zero]
  decide

example : pbwtRank S₀ 2 2 = 1 := by
  change (pbwtOrder S₀ (0 + 1 + 1)).idxOf 2 = _
  rw [pbwtOrder_succ S₀ (by decide),
    pbwtOrder_succ S₀ (by decide), pbwtOrder_zero]
  decide

-- Through the main theorem: a block, and a set that is not row-maximal.
example : IsMaximalPerfectBlock S₀ {0, 2} 0 1 :=
  ((maximal_perfect_haplotype_blocks_linear_time S₀).2.2.2.1.2.1 _ _ _).1 (by decide)

example : IsMaximalPerfectBlock S₀ {1, 2} 3 3 :=
  ((maximal_perfect_haplotype_blocks_linear_time S₀).2.2.2.1.2.1 _ _ _).1 (by decide)

example : ¬ IsMaximalPerfectBlock S₀ {1, 2} 1 1 := fun h =>
  absurd (((maximal_perfect_haplotype_blocks_linear_time S₀).2.2.2.1.2.1 _ _ _).2 h)
    (by decide)

-- Lemma 1 for the block `({0, 2}, 0, 1)`: its rows have the ranks `0` and `1` of `a_2`.
example : ∃ x y, ({0, 2} : Finset (Fin 3)).image (pbwtRank S₀ 2) = Finset.Icc x y ∧
    IsAvailableBlock S₀ 0 1 x y :=
  (maximal_perfect_haplotype_blocks_linear_time S₀).1 _ _ _
    (((maximal_perfect_haplotype_blocks_linear_time S₀).2.2.2.1.2.1 _ _ _).1 (by decide))

-- A ternary matrix: rows `012`, `011` and `210`.
private def S₁ : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 1, 1], ![2, 1, 0]]

example : decodeBlocks (findBlocks S₁).ret = [({0, 1}, 0, 1), ({0, 1, 2}, 1, 1)] := by
  decide

-- Fewer than two rows, or no sites: no block, after the unit-cost test.
example (S : Fin 1 → Fin 5 → Fin 2) : (findBlocks S).ret = [] ∧ (findBlocks S).time = 1 := by
  simp [findBlocks]

example (S : Fin 0 → Fin 5 → Fin 2) : (findBlocks S).ret = [] := by simp [findBlocks]

example (S : Fin 4 → Fin 0 → Fin 2) : (findBlocks S).ret = [] := by simp [findBlocks]

example (S : Fin 1 → Fin 5 → Fin 2) (K : Finset (Fin 1)) (i j : ℕ) :
    ¬ IsMaximalPerfectBlock S K i j := fun h =>
  by simpa [findBlocks, decodeBlocks] using
    ((maximal_perfect_haplotype_blocks_linear_time S).2.2.2.1.2.1 K i j).2 h

-- Two identical rows: a single block over every site.
example : decodeBlocks (findBlocks (![![1, 0, 1], ![1, 0, 1]] : Fin 2 → Fin 3 → Fin 2)).ret =
    [({0, 1}, 0, 2)] := by
  decide

-- Two rows that differ at every site: no block.
example : decodeBlocks (findBlocks (![![1, 0, 1], ![0, 1, 0]] : Fin 2 → Fin 3 → Fin 2)).ret =
    [] := by
  decide

end Cslib.Bioinformatics.Haplotyping.PerfectHaplotypeBlocks.Tests
