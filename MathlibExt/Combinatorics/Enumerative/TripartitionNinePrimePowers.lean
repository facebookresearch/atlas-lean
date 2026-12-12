/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsTripleTwoPrimePowerModEightAndTwentyFour

/-! # A ninefold progression for 2-regular tripartitions

In the prime-power congruence replace the free parameter by `9 * n + p`. This preserves
nondivisibility by `p` and makes the new parameter nonzero modulo three, even when `3 ∣ n`.
-/

namespace MetaMathlibExt

/--
**Prime-power congruences modulo 24 for triples of 2-regular partitions.** Let $T_2(n)$ be
the number of triples of 2-regular partitions (partitions with no even part) whose sizes add up
to $n$. Let $p \ne 3$ be a prime with $p \equiv 3$, $5$ or $7 \pmod 8$. Then for all natural
numbers $n$ and $\alpha$ with $p \nmid n$,
$$T_2\left(9 p^{2\alpha+1} n + \frac{9 p^{2\alpha+2} - 1}{8}\right) \equiv 0 \pmod{24}.$$
Since $p$ is odd, the fraction is an integer.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Corollary 2, equation
cor.9pmod24.
-/
public theorem tripleTwo_nine_primePower_mod_twentyFour (p n α : ℕ)
    (hp : Nat.Prime p) (hres : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)
    (hp3 : p ≠ 3) (hpn : ¬ p ∣ n) :
    Nat.ModEq 24
      (tripleRegularPartitionCount 2
        (9 * p ^ (2 * α + 1) * n + (9 * p ^ (2 * α + 2) - 1) / 8)) 0 := by
  have hp₃ : ¬ p ∣ 3 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have hn' : ¬ p ∣ 9 * n + p := by
    rw [Nat.dvd_add_left (dvd_refl p), hp.dvd_mul, show 9 = 3 * 3 by decide, hp.dvd_mul]
    simp [hp₃, hpn]
  have h₃ : ¬ 3 ∣ 9 * n + p := by
    rw [Nat.dvd_add_right (show 3 ∣ 9 * n from ⟨3 * n, by ring⟩)]
    exact fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have h := (tripleTwo_primePower_mod_eight_and_twentyFour p (9 * n + p) α hp hres hn').2 h₃
  have shift (u : ℕ) (hu : 0 < u) : (9 * u - 1) / 8 = u + (u - 1) / 8 := by omega
  rw [shift _ (Nat.pow_pos hp.pos)]
  convert h using 2
  rw [pow_succ p (2 * α + 1)]
  ring

end MetaMathlibExt
