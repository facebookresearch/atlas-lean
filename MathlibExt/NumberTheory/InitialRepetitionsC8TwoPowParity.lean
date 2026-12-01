/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.InitialRepetitionsC8
import MathlibExt.NumberTheory.SquaresModTwoPow

/-!
# Parity of $c_8$ on progressions modulo powers of two

For $k \ge 1$ and $n \ge 0$, the count $c_8(2^{2k}n+r)$ is even if $0 \le r < 2^{2k}$
and $15r+1$ is congruent to $2^{2k-1}$ or $2^{2k-1}+2^{2k-2}$ modulo $2^{2k}$. Likewise,
$c_8(2^{2k+1}n+r)$ is even if $0 \le r < 2^{2k+1}$ and $15r+1$ is congruent to
$2^{2k}+2^{2k-2}$ modulo $2^{2k+1}$. These residues are nonsquares at the stated moduli, so
the nonsquare parity criterion applies.

We use the paper's generating-function convention for $c_8$, as in `initialRepetitionsC8`:
when the largest odd part is $1$, that part may occur twice.

## References

* John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
  Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
  pp. 1–12, Corollary 1 (pp. 8–9), using Lemmas 2–3 and Theorem 11.
  <https://math.colgate.edu/~integers/z32/z32.pdf>
* Darlison Nyirenda and Beaullah Mugwangwavari, *Modulo 2 congruences for partitions with initial
  repetitions*, Boletín de la Sociedad Matemática Mexicana (3) 29, no. 3 (2023), Article 72,
  proof of Theorem 9 (the generating function for $c_8$).
  <https://doi.org/10.1007/s40590-023-00538-8>
-/

namespace MetaMathlibExt

/-- **Parity of $c_8$ on residue classes modulo powers of $2$.** Let $c_8$ be the
initial-repetitions partition function of Nyirenda and Mugwangwavari, and let $k \ge 1$,
$n \ge 0$ and $r \ge 0$ be integers. If $r < 2^{2k}$ and $15r \equiv 2^{2k-1} - 1 \pmod{2^{2k}}$,
then $c_8(2^{2k} n + r)$ is even. If $r < 2^{2k}$ and
$15r \equiv 2^{2k-1} + 2^{2k-2} - 1 \pmod{2^{2k}}$, then $c_8(2^{2k} n + r)$ is even. If
$r < 2^{2k+1}$ and $15r \equiv 2^{2k} + 2^{2k-2} - 1 \pmod{2^{2k+1}}$, then
$c_8(2^{2k+1} n + r)$ is even.

These $r$ are the paper's least nonnegative residues $r_{k,1}$, $r_{k,2}$, $r_{k,3}$.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Corollary 1 (`integers-2025-A32-cor-1`). -/
public theorem initialRepetitionsC8_two_pow_mul_add_even (k n r : ℕ) (hk : 1 ≤ k) :
    (r < 2 ^ (2 * k) → (15 * r : ℤ) ≡ 2 ^ (2 * k - 1) - 1 [ZMOD 2 ^ (2 * k)] →
        Even (initialRepetitionsC8 (2 ^ (2 * k) * n + r))) ∧
      (r < 2 ^ (2 * k) → (15 * r : ℤ) ≡ 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) - 1 [ZMOD 2 ^ (2 * k)] →
        Even (initialRepetitionsC8 (2 ^ (2 * k) * n + r))) ∧
      (r < 2 ^ (2 * k + 1) →
        (15 * r : ℤ) ≡ 2 ^ (2 * k) + 2 ^ (2 * k - 2) - 1 [ZMOD 2 ^ (2 * k + 1)] →
        Even (initialRepetitionsC8 (2 ^ (2 * k + 1) * n + r))) := by
  have even_of_residue {m x : ℕ}
      (h : (15 * r : ℤ) ≡ (x : ℤ) - 1 [ZMOD (m : ℤ)])
      (hx : ¬ IsSquare (x : ZMod m)) : Even (initialRepetitionsC8 (m * n + r)) := by
    have hr : (15 : ZMod m) * (r : ZMod m) + 1 = (x : ZMod m) := by
      have h' := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h.add_right 1)
      simpa only [sub_add_cancel, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using h'
    apply initialRepetitionsC8_even_of_not_isSquare
    intro hs
    apply hx
    rw [← hr]
    simpa only [Nat.coe_castRingHom, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      ZMod.natCast_self, zero_mul, zero_add] using IsSquare.map (Nat.castRingHom (ZMod m)) hs
  have hsum_lt {a b : ℕ} (hab : a < b) : (2 : ℕ) ^ b + 2 ^ a < 2 ^ (b + 1) := by
    rw [pow_succ]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
    omega
  have h₂ : (2 : ℕ) ^ (2 * k - 1) + 2 ^ (2 * k - 2) < 2 ^ (2 * k) := by
    simpa only [show 2 * k - 1 + 1 = 2 * k by omega] using
      hsum_lt (a := 2 * k - 2) (b := 2 * k - 1) (by omega)
  have h₁ : (2 : ℕ) ^ (2 * k - 1) < 2 ^ (2 * k) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h₃ : (2 : ℕ) ^ (2 * k) + 2 ^ (2 * k - 2) < 2 ^ (2 * k + 1) := hsum_lt (by omega)
  refine ⟨fun _ hr => ?_, fun _ hr => ?_, fun _ hr => ?_⟩
  · apply even_of_residue (x := 2 ^ (2 * k - 1))
    · exact_mod_cast hr
    · exact ((isSquare_mod_two_pow_odd_not_even_iff k _ h₁).mpr (Or.inl rfl)).2
  · apply even_of_residue (x := 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2))
    · exact_mod_cast hr
    · exact ((isSquare_mod_two_pow_odd_not_even_iff k _ h₂).mpr (Or.inr rfl)).2
  · apply even_of_residue (x := 2 ^ (2 * k) + 2 ^ (2 * k - 2))
    · exact_mod_cast hr
    · exact ((isSquare_mod_two_pow_even_not_odd_iff k _ h₃).mpr rfl).2

end MetaMathlibExt
