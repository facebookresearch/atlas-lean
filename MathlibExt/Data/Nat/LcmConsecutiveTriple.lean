/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Ring.RingNF

/-!
# The least common multiple of three consecutive integers

The lower bound holds for every natural `n`, with natural-number subtraction and division.
For `n ≥ 2`, consecutive integers are coprime, and `n - 1` and `n + 1` share at most the factor
`2`, so the least common multiple loses at most a factor of `2` from the product (it equals the
product for even `n` and half of it for odd `n`). For `n = 0` or `n = 1`, `n - 1` is zero under
natural-number subtraction, and both sides of the bound are zero.
-/

@[expose] public section

namespace Nat

/-- For every natural `n`, `(n - 1) * n * (n + 1) / 2 ≤ lcm (n - 1) (lcm n (n + 1))`,
with natural-number subtraction and division. -/
theorem sub_one_mul_mul_add_one_div_two_le_lcm (n : ℕ) :
    (n - 1) * n * (n + 1) / 2 ≤
      Nat.lcm (n - 1) (Nat.lcm n (n + 1)) := by
  by_cases hn : n = 0
  · subst n
    simp
  let a := n - 1
  let b := n
  let c := n + 1
  have hbc_succ : b + 1 = c := by
    dsimp [b, c]
  have hab_succ : a + 1 = b := by
    dsimp [a, b]
    omega
  have hac_two : a + 2 = c := by
    dsimp [a, c]
    omega
  have hgcd_bc : Nat.gcd b c = 1 := by
    let e := Nat.gcd b c
    have heb : e ∣ b := by
      dsimp [e]
      exact Nat.gcd_dvd_left b c
    have hec : e ∣ c := by
      dsimp [e]
      exact Nat.gcd_dvd_right b c
    rcases heb with ⟨x, hx⟩
    rcases hec with ⟨y, hy⟩
    have heq : e * x + 1 = e * y := by
      calc
        e * x + 1 = b + 1 := by rw [hx]
        _ = c := hbc_succ
        _ = e * y := hy
    have he1 : e ∣ 1 := by
      refine ⟨y - x, ?_⟩
      calc
        1 = e * y - e * x := by omega
        _ = e * (y - x) := by
          rw [Nat.mul_sub_left_distrib]
    exact Nat.dvd_one.mp he1
  have hlcm_bc : Nat.lcm b c = b * c := by
    have h := Nat.gcd_mul_lcm b c
    simpa [hgcd_bc] using h
  let d := Nat.gcd a (b * c)
  have hda : d ∣ a := by
    dsimp [d]
    exact Nat.gcd_dvd_left a (b * c)
  have hdbc : d ∣ b * c := by
    dsimp [d]
    exact Nat.gcd_dvd_right a (b * c)
  rcases hda with ⟨x, hx⟩
  rcases hdbc with ⟨y, hy⟩
  have heq : d * (x * c) + c = d * y := by
    calc
      d * (x * c) + c = (d * x + 1) * c := by ring
      _ = (a + 1) * c := by rw [hx]
      _ = b * c := by rw [hab_succ]
      _ = d * y := hy
  have hdc : d ∣ c := by
    refine ⟨y - x * c, ?_⟩
    calc
      c = d * y - d * (x * c) := by omega
      _ = d * (y - x * c) := by
        rw [Nat.mul_sub_left_distrib]
  rcases hdc with ⟨z, hz⟩
  have heq_two : d * x + 2 = d * z := by
    calc
      d * x + 2 = a + 2 := by rw [hx]
      _ = c := hac_two
      _ = d * z := hz
  have hd_two : d ∣ 2 := by
    refine ⟨z - x, ?_⟩
    calc
      2 = d * z - d * x := by omega
      _ = d * (z - x) := by
        rw [Nat.mul_sub_left_distrib]
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by omega) hd_two
  have houter : d * Nat.lcm a (b * c) = a * (b * c) := by
    dsimp [d]
    exact Nat.gcd_mul_lcm a (b * c)
  have hbound : a * b * c ≤ 2 * Nat.lcm a (b * c) := by
    calc
      a * b * c = a * (b * c) := by ring
      _ = d * Nat.lcm a (b * c) := houter.symm
      _ ≤ 2 * Nat.lcm a (b * c) := by
        exact Nat.mul_le_mul_right (Nat.lcm a (b * c)) hd_le
  have hhalf : a * b * c / 2 ≤ Nat.lcm a (b * c) := by
    omega
  change a * b * c / 2 ≤ Nat.lcm a (Nat.lcm b c)
  rw [hlcm_bc]
  exact hhalf

end Nat
