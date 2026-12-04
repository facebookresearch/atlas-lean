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
  `WantedExt/Combinatorics/Enumerative/SchreierTypeSetsWanted.lean`.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.FloorNonMultiples
public import MathlibExt.Combinatorics.Enumerative.SchreierAvoidingMultiplesCount
public import MathlibExt.Combinatorics.Enumerative.SchreierParentBBinomial
public import MathlibExt.Combinatorics.Enumerative.SchreierParentDBinomial
public import WantedExt.Combinatorics.Enumerative.SchreierTypeSetsWanted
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

/-- **Initial values of the parent sequence.** For all natural numbers $u$ and $n$ with $n < 2u$,
the parent sequence $d_{u,n}$ satisfies $d_{u,n} = 1$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 4. -/
theorem schreierParentD_of_lt {u n : ℕ} (hn : n < 2 * u) : schreierParentD u n = 1 := by
  rw [schreierParentD]
  split_ifs <;> first | rfl | omega

/-- **Recurrence for the parent sequence.** For all natural numbers $u \ge 1$ and $n \ge 2u$, the
parent sequence $d_{u,n}$ satisfies $d_{u,n} = d_{u,n-u} + d_{u,n-2u+1}$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 4. -/
theorem schreierParentD_rec {u n : ℕ} (hu : 1 ≤ u) (hn : 2 * u ≤ n) :
    schreierParentD u n = schreierParentD u (n - u) + schreierParentD u (n - 2 * u + 1) := by
  rw [schreierParentD]
  split_ifs <;> first | rfl | omega

/-- **Schreier sets avoiding multiples are counted by a subsequence of the parent sequence.**
For every integer $u \ge 2$ and every integer $n \ge 1$, the number $|D_{u,n}|$ of Schreier-type
sets avoiding multiples of $u$ equals the term $d_{u,un-(u-1)}$ of the parent sequence $d_{u,m}$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Proposition 3 (`integers-2026-A53-prop-3`). -/
public theorem_wanted schreierAvoidingMultiplesCount_eq_schreierParentD {u n : ℕ} (hu : 2 ≤ u)
    (hn : 1 ≤ n) :
    schreierAvoidingMultiplesCount u n = schreierParentD u (u * n - (u - 1))

end

end MetaMathlibExt
