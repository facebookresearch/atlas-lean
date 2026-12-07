/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.RookDecomposition
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.RookThreeStep

/-!
# Periodicity of the max-rook partition count

The generating function gives the change in the number of partitions with max-rook number
three when the size increases by three from any size $n>9$. Iterating gives periodicity
modulo any natural number $p\ge 2$ with period $3p$.

## References

* N. Guru Sharan, *Rook Decomposition of the Partition Function*, Journal of Integer
  Sequences 29 (2026), Article 26.2.6, pp. 1–24, Theorem 6, second part, p. 15.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Sharan/sharan2.pdf
-/

namespace MetaMathlibExt

namespace maxRookPartitionCount_three_modEq

/-- Sum the three-step differences along the progression starting at `n`. -/
private theorem difference (n : ℕ) (hn : 9 < n) (k : ℕ) :
    (maxRookPartitionCount 3 (n + 3 * (k + 1)) : ℤ) - maxRookPartitionCount 3 n =
      ((k : ℤ) + 1) * (4 * (n : ℤ) - 9 + 6 * k) := by
  induction k with
  | zero => simpa using maxRookPartitionCount_three_add_three n hn
  | succ k ih =>
    have hs := maxRookPartitionCount_three_add_three (n + 3 * (k + 1)) (by omega)
    rw [Nat.mul_succ 3 (k + 1), ← Nat.add_assoc, Nat.cast_succ]
    push_cast at hs
    linear_combination hs + ih

end maxRookPartitionCount_three_modEq

/-- **Periodicity of $R_3(n)$ modulo $p$.** Let $R_3(n)$ be the number of partitions of $n$
with max-rook number $3$. For all natural numbers $p \ge 2$ and $n > 9$,
$R_3(n + 3p) \equiv R_3(n) \pmod{p}$.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 6, second part
(`jis-2026-26.2.6-thm-6`). -/
public theorem maxRookPartitionCount_three_modEq (p n : ℕ) (hp : 2 ≤ p) (hn : 9 < n) :
    maxRookPartitionCount 3 (n + 3 * p) ≡ maxRookPartitionCount 3 n [MOD p] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd, Nat.cast_succ]
  exact ⟨_, maxRookPartitionCount_three_modEq.difference n hn k⟩

end MetaMathlibExt
