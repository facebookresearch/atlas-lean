/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Linear recurrences from counting Schreier-type multisets

Statements from Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and
Zachary Louis Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26
(2026), Article A53.

The paper's `ℕ` is the positive integers. For positive `s, p, n`:

* `A^{(s)}_{p,n}` is the set of multisets `F` drawn from `{1^s, …, (n - 1)^s, n}` (each of
  `1, …, n - 1` with multiplicity at most `s`, and `n` at most once) with `n ∈ F` and
  `min F ≥ p|F|` (`schreierMultisetCount`);
* `B^{(s)}_{p,n}` is the colored version: the `s` copies of each `k < n` carry distinct colors
  `0, …, s - 1`, encoded as pairs `(k, c)`, and `n` is the single pair `(n, 0)`
  (`coloredSchreierMultisetCount`);
* `D_{u,n}` is the set of Schreier sets `F ⊆ G_{u,n}` containing `⌊(un - 1)/(u - 1)⌋`, where
  `G_{u,n}` is the set of the first `n` positive integers not divisible by `u`
  (`schreierAvoidingMultiplesCount`), with `IsSchreier` from
  `MathlibExt/Combinatorics/Enumerative/SchreierSparseCount.lean`.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.FloorNonMultiples
public import MathlibExt.Combinatorics.Enumerative.SchreierAvoidingMultiplesCount
public import MathlibExt.Combinatorics.Enumerative.SchreierParentBBinomial
public import MathlibExt.Combinatorics.Enumerative.SchreierParentDBinomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.RefinedSchreierMinimum
public import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount
public import MathlibExt.Combinatorics.Enumerative.SchreierStrongSparsePartitionCount
public import MathlibExt.Combinatorics.Enumerative.StrongSchreierCount
public import MathlibExt.Combinatorics.Enumerative.ColoredSchreierMultisetCount
public import MathlibExt.Combinatorics.Enumerative.SchreierMultisetCount

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

@[expose] public section

/-- **Small values of the colored Schreier multiset count.** The numbers of colored Schreier-type
multisets satisfy $|B^{(2)}_{1,4}| = 6$ and $|B^{(2)}_{2,5}| = 3$ (Table 2 of the paper).

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Table 2. -/
theorem coloredSchreierMultisetCount_small :
    coloredSchreierMultisetCount 2 1 4 = 6 ∧ coloredSchreierMultisetCount 2 2 5 = 3 := by
  decide

/-- **The first four positive integers not divisible by 3.** The set $G_{3,4}$ of the first four
positive integers not divisible by $3$ is $\{1, 2, 4, 5\}$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 1. -/
theorem firstNonMultiples_three_four : firstNonMultiples 3 4 = {1, 2, 4, 5} := by
  decide

/-- **Small values of the count of Schreier sets avoiding multiples.** The numbers of Schreier-type
sets avoiding multiples satisfy $|D_{2,6}| = 12$ and $|D_{3,6}| = 9$ (Table 3 of the paper).

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Table 3. -/
theorem schreierAvoidingMultiplesCount_small :
    schreierAvoidingMultiplesCount 2 6 = 12 ∧ schreierAvoidingMultiplesCount 3 6 = 9 := by
  decide

end

end MetaMathlibExt
