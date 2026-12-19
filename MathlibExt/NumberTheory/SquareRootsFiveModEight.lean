/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Square roots at primes congruent to five modulo eight

## References

* A. Menezes, P. van Oorschot and S. Vanstone, [*Handbook of Applied Cryptography*, Chapter 3](https://cacr.uwaterloo.ca/hac/about/chap3.pdf#page=16),
  §3.5.1, Algorithm 3.37, p. 101.
-/

namespace ZMod

/-- **Explicit square roots at primes congruent to five modulo eight.** For a nonzero square $a$
modulo such a prime $p$, put $d=a^{(p-1)/4}$. Then $d$ is $1$ or $-1$. In the first case set
$r=a^{(p+3)/8}$, and in the second set $r=2a(4a)^{(p-5)/8}$. The roots of $a$ are $r$ and $-r$.

Source: A. Menezes, P. van Oorschot and S. Vanstone, [*Handbook of Applied Cryptography*](https://cacr.uwaterloo.ca/hac/about/chap3.pdf#page=16),
§3.5.1, Algorithm 3.37, p. 101. -/
public theorem sq_eq_iff_five_mod_eight {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a : ZMod p} (ha : a ≠ 0) (hs : IsSquare a) :
    let d := a ^ ((p - 1) / 4)
    let r := if d = 1 then a ^ ((p + 3) / 8) else 2 * a * (4 * a) ^ ((p - 5) / 8)
    (d = 1 ∨ d = -1) ∧ ∀ x : ZMod p, x ^ 2 = a ↔ x = r ∨ x = -r := by
  intro d r
  have hd : d = 1 ∨ d = -1 := sq_eq_one_iff.mp <| by
    rw [show d ^ 2 = a ^ (p / 2) by dsimp [d]; rw [← pow_mul]; congr 1; omega]
    exact (euler_criterion p ha).mp hs
  refine ⟨hd, fun x ↦ ?_⟩
  suffices hr : r ^ 2 = a by rw [← hr, sq_eq_sq_iff_eq_or_eq_neg]
  by_cases h : d = 1
  · simp only [r, ite_eq_left h, ← pow_mul]
    rw [show (p + 3) / 8 * 2 = (p - 1) / 4 + 1 by omega, pow_succ]
    change d * a = a
    rw [h, one_mul]
  · have hd' : d = -1 := hd.resolve_left h
    have hF : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; omega
    have htwo : (2 : ZMod p) ^ (p / 2) = -1 := by
      have hχ : quadraticChar (ZMod p) 2 = -1 := by
        rw [quadraticChar_two hF, card, χ₈_nat_mod_eight, hp]; decide
      have he := quadraticChar_eq_pow_of_char_ne_two' hF (2 : ZMod p)
      rw [hχ, card] at he; simpa using he.symm
    let k := (p - 5) / 8
    have h₁ : p / 2 = 4 * k + 2 := by dsimp [k]; omega
    have h₂ : (p - 1) / 4 = 2 * k + 1 := by dsimp [k]; omega
    calc
      r ^ 2 = (2 * a * (4 * a) ^ k) ^ 2 := by simp only [r, ite_eq_right h, k]
      _ = (2 : ZMod p) ^ (p / 2) * d * a := by
        dsimp only [d]
        rw [h₁, h₂, pow_add (2 : ZMod p) (4 * k) 2, pow_succ a (2 * k),
          Nat.mul_comm 4 k, pow_mul (2 : ZMod p) k 4, Nat.mul_comm 2 k, pow_mul a k 2,
          mul_pow (4 : ZMod p) a k, show (4 : ZMod p) = 2 ^ 2 by norm_num,
          ← pow_mul (2 : ZMod p) 2 k, Nat.mul_comm 2 k, pow_mul]
        ring
      _ = a := by rw [htwo, hd']; ring

end ZMod
