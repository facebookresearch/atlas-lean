/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.InitialRepetitionsC8Prime
import MathlibExt.NumberTheory.SquaresModTwoPow

/-!
# Parity of $c_8'$ on progressions modulo powers of two

Each of the three residue classes in Corollary 3 of Greene and Sellers makes $15N+4$
a nonsquare modulo the corresponding power of two. A natural-number square would remain
a square upon reduction, so Theorem 13 gives the parity of $c_8'(N)$.

## References

* John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
  Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
  Corollary 3 (p. 11), using Lemmas 2–3 and Theorem 13.
  <https://math.colgate.edu/~integers/z32/z32.pdf>
* The proof adapts the residue argument for the unprimed count in
  `MathlibExt/NumberTheory/InitialRepetitionsC8TwoPowParity.lean`.
-/

namespace MetaMathlibExt

/-- **Parity of $c_8'$ on residue classes modulo powers of $2$.** Let $c_8'$ be the partition
function that counts partitions with a possibly distinguished part, and let $k \ge 1$, $n \ge 0$
and $r \ge 0$ be integers. If $r < 2^{2k}$ and $15r \equiv 2^{2k-1} - 4 \pmod{2^{2k}}$, then
$c_8'(2^{2k} n + r)$ is even. If $r < 2^{2k}$ and
$15r \equiv 2^{2k-1} + 2^{2k-2} - 4 \pmod{2^{2k}}$, then $c_8'(2^{2k} n + r)$ is even. If
$r < 2^{2k+1}$ and $15r \equiv 2^{2k} + 2^{2k-2} - 4 \pmod{2^{2k+1}}$, then
$c_8'(2^{2k+1} n + r)$ is even.

These $r$ are the paper's least nonnegative residues $r'_{k,1}$, $r'_{k,2}$, $r'_{k,3}$.
In each case, the primed parity criterion applies when $15N+4$ is not a square, where
$N=2^e n+r$ and $e$ is the displayed exponent of $2$. The offset $4$ is specific to the
possibly distinguished-part count $c_8'$; the unprimed count $c_8$ instead uses $15N+1$.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Corollary 3 (`integers-2025-A32-cor-3`). -/
public theorem initialRepetitionsC8Prime_two_pow_mul_add_even (k n r : ℕ) (hk : 1 ≤ k) :
    (r < 2 ^ (2 * k) → (15 * r : ℤ) ≡ 2 ^ (2 * k - 1) - 4 [ZMOD 2 ^ (2 * k)] →
        Even (initialRepetitionsC8Prime (2 ^ (2 * k) * n + r))) ∧
      (r < 2 ^ (2 * k) → (15 * r : ℤ) ≡ 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) - 4 [ZMOD 2 ^ (2 * k)] →
        Even (initialRepetitionsC8Prime (2 ^ (2 * k) * n + r))) ∧
      (r < 2 ^ (2 * k + 1) →
        (15 * r : ℤ) ≡ 2 ^ (2 * k) + 2 ^ (2 * k - 2) - 4 [ZMOD 2 ^ (2 * k + 1)] →
        Even (initialRepetitionsC8Prime (2 ^ (2 * k + 1) * n + r))) := by
  have even_of_residue {m x : ℕ}
      (h : (15 * r : ℤ) ≡ (x : ℤ) - 4 [ZMOD (m : ℤ)])
      (hx : ¬ IsSquare (x : ZMod m)) : Even (initialRepetitionsC8Prime (m * n + r)) := by
    have hr : (15 : ZMod m) * (r : ZMod m) + 4 = (x : ZMod m) := by
      have h' := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h.add_right 4)
      simpa only [sub_add_cancel, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
        using h'
    apply initialRepetitionsC8Prime_even_of_not_isSquare
    intro hs
    apply hx
    rw [← hr]
    simpa only [Nat.coe_castRingHom, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      ZMod.natCast_self, zero_mul, zero_add] using IsSquare.map (Nat.castRingHom (ZMod m)) hs
  have hsum_lt {a b : ℕ} (hab : a < b) : (2 : ℕ) ^ b + 2 ^ a < 2 ^ (b + 1) := by
    rw [pow_succ]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
    omega
  have h₁ : (2 : ℕ) ^ (2 * k - 1) < 2 ^ (2 * k) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h₂ : (2 : ℕ) ^ (2 * k - 1) + 2 ^ (2 * k - 2) < 2 ^ (2 * k) := by
    simpa only [show 2 * k - 1 + 1 = 2 * k by omega] using
      hsum_lt (a := 2 * k - 2) (b := 2 * k - 1) (by omega)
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
