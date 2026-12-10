/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Interval
public import MathlibExt.Combinatorics.Enumerative.NColorCompositions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The alternate-tail identity for the Hopkins–Wang tribonacci numbers

For the sequence with initial values `1, 0, 1`, write `D(j) = t(j) - t(j-1)`.
The three-term recurrence gives `D(j) - D(j-2) = 2t(j-3)` for `j ≥ 3`. Summing in steps of two
leaves `D(2) = 1` for even indices and `D(3) = 1` for odd indices.
-/

public section

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

private theorem gap_step (j : ℤ) (hj : 0 ≤ j) :
    trib (j + 3) - trib (j + 2) - (trib (j + 1) - trib j) = 2 * trib j := by
  lift j to ℕ using hj
  have cast (k : ℕ) : trib (k : ℤ) = tribNat k := by simp [trib]
  change trib (↑(j + 3 : ℕ)) - trib (↑(j + 2 : ℕ)) -
    (trib (↑(j + 1 : ℕ)) - trib (↑j)) = 2 * trib (↑j)
  simp only [cast]
  have hrec : tribNat (j + 3) = tribNat (j + 2) + tribNat (j + 1) + tribNat j := rfl
  omega

/-- **Tribonacci numbers from $t(n-1)$ and alternate earlier terms.** Let $t$ be the tribonacci
numbers with $t(0) = 1$, $t(1) = 0$, $t(2) = 1$ and $t(n) = t(n-1) + t(n-2) + t(n-3)$ for
$n \ge 3$, extended by $t(n) = 0$ for $n < 0$. For every integer $n \ge 3$,
$$t(n) = t(n-1) + 1 + 2 \sum_{i=1}^{\lfloor n/2 \rfloor - 1} t(n-2i-1).$$

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 7. -/
theorem trib_eq_add_one_add_sum (n : ℤ) (hn : 3 ≤ n) :
    trib n = trib (n - 1) + 1 +
      2 * ∑ i ∈ Finset.Icc 1 (n / 2 - 1), trib (n - 2 * i - 1) := by
  let m := (n / 2 - 1).toNat
  let d (k : ℕ) := trib (n - 2 * k) - trib (n - 2 * k - 1)
  have hm : (m : ℤ) = n / 2 - 1 := by dsimp [m]; omega
  have hstep (k : ℕ) (hk : k < m) :
      d k - d (k + 1) = 2 * trib (n - 2 * (1 + (k : ℤ)) - 1) := by
    let j := n - 2 * (1 + (k : ℤ)) - 1
    have h := gap_step j (by dsimp [j]; omega)
    dsimp only [d]
    rw [show n - 2 * (k : ℤ) = j + 3 by dsimp [j]; omega,
      show j + 3 - 1 = j + 2 by omega,
      show n - 2 * ((k + 1 : ℕ) : ℤ) = j + 1 by dsimp [j]; omega,
      show j + 1 - 1 = j by omega]
    exact h
  have hend : d m = 1 := by
    rcases show n - 2 * (m : ℤ) = 2 ∨ n - 2 * (m : ℤ) = 3 by omega with h | h <;>
      simp only [d, h] <;> decide
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  simp only [add_sub_cancel_right, Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]
  change trib n = trib (n - 1) + 1 + 2 * ∑ k ∈ Finset.range m, trib (n - 2 * (1 + (k : ℤ)) - 1)
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun k hk => (hstep k (Finset.mem_range.mp hk)).symm),
    Finset.sum_range_sub', hend]
  simp [d]

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
