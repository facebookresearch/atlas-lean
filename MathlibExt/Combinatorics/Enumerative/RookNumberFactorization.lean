/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Goldman–Joichi–White factorization of the rook numbers of a Ferrers board

For `m = 1`, every Ferrers board is a singleton board. The Goldman–Joichi–White factorization
then follows by identifying the level rook numbers with the weighted file numbers and applying
`weightedFileNumber_factorization`.
-/

namespace MetaMathlibExt

/-- **Goldman–Joichi–White factorization theorem.** Let $B = (b_1, \dots, b_n)$ be a Ferrers
board, that is $b_1 \le \dots \le b_n$, and let $r_k(B) = r_{k,1}(B)$ be the number of placements
of $k$ non-attacking rooks on $B$ (no two in the same row or column). Then for every integer $x$,
$$
\sum_{k=0}^{n} r_k(B)\, x\downarrow_{n-k} = \prod_{i=1}^{n} \bigl(x + b_i - (i-1)\bigr),
$$
where $x\downarrow_j = x(x-1)\cdots(x-j+1)$ is the falling factorial, the $m$-falling factorial
for $m = 1$.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Theorem 1 (Goldman, Joichi and White) (`integers-2024-A58-thm-1`). -/
public theorem rookNumber_factorization (b : List ℕ) (hb : b.Pairwise (· ≤ ·)) (x : ℤ) :
    ∑ k ∈ Finset.range (b.length + 1),
        (levelRookNumber 1 b k : ℤ) * mFallingFactorial x (b.length - k) 1 =
      ∏ i ∈ Finset.range b.length, (x + b.getD i 0 - i) := by
  have hs : IsSingletonBoard 1 b := ⟨hb, fun _ _ h => (h (Nat.mod_one _)).elim⟩
  have h := weightedFileNumber_factorization 1 le_rfl b hb x
  simpa only [weightedFileNumber_eq_levelRookNumber_of_singleton 1 le_rfl b hs,
    Nat.cast_one, one_mul] using h

end MetaMathlibExt
