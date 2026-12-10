/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral right half-triangles of isosceles Heron triangles

For equal sides $a$ and base $b$, Heron's equation becomes $16K^2+b^4=4a^2b^2$.
Evenness of $b$ gives an integral half-base $t$. The altitude $K/t$ is a rational number
whose square is an integer, so it too is integral.

## References

* J. Fricke, *On Heron Simplices and Integer Embedding*, §1.2.2, Proposition 1.5, p. 2,
  [arXiv:math/0112239v1](https://arxiv.org/abs/math/0112239v1).
-/

namespace MathlibExt.NumberTheory

/-- **Integral halves of an isosceles Heron triangle.** Let $a$, $b$ and $K$ be natural numbers
with $b>0$ and $K>0$. Heron's area equation for sides $a,a,b$ and area $K$, in the form
$16K^2+b^4=4a^2b^2$, holds if and only if there are positive integers $t$ and $h$ with $b=2t$,
$t^2+h^2=a^2$ and $K=th$.

Source: J. Fricke, *On Heron Simplices and Integer Embedding*, §1.2.2, Proposition 1.5, p. 2,
[arXiv:math/0112239v1](https://arxiv.org/abs/math/0112239v1); the reverse direction is the
area formula for the two halves. -/
public theorem isosceles_heron_iff {a b K : ℕ} (hb : 0 < b) (hK : 0 < K) :
    16 * K ^ 2 + b ^ 4 = 4 * a ^ 2 * b ^ 2 ↔
      ∃ t h : ℕ, 0 < t ∧ 0 < h ∧ b = 2 * t ∧ t ^ 2 + h ^ 2 = a ^ 2 ∧ K = t * h := by
  constructor
  · intro he
    have hmod := congrArg (fun z : ℕ ↦ (z : ZMod 2)) he
    push_cast at hmod
    have test : ∀ a b k : ZMod 2, 16 * k ^ 2 + b ^ 4 = 4 * a ^ 2 * b ^ 2 → b = 0 := by decide
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff b 2).mp (test _ _ _ hmod)
    have ht0 : 0 < t := by omega
    rw [ht] at he
    have H : K ^ 2 + t ^ 4 = a ^ 2 * t ^ 2 := by nlinarith only [he]
    let z : ℤ := (a : ℤ) ^ 2 - (t : ℤ) ^ 2
    have hz : (z : ℚ) = (K / (t : ℚ)) * (K / (t : ℚ)) := by
      have HH : (K : ℚ) ^ 2 + (t : ℚ) ^ 4 = (a : ℚ) ^ 2 * (t : ℚ) ^ 2 := by exact_mod_cast H
      dsimp [z]; push_cast; field_simp; nlinarith only [HH]
    obtain ⟨u, hu⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (z : ℚ) from ⟨_, hz⟩)
    have hsq : t ^ 2 + u.natAbs ^ 2 = a ^ 2 := by
      zify; dsimp [z] at hu; nlinarith [sq_abs u]
    have harea : K = t * u.natAbs := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by
      nlinarith only [H, congrArg (fun x : ℕ ↦ x * t ^ 2) hsq])
    exact ⟨t, u.natAbs, ht0, by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at harea; omega,
      ht, hsq, harea⟩
  · rintro ⟨t, h, _, _, rfl, htri, rfl⟩; rw [← htri]; ring

/-- **No equilateral Heron triangle.** Let $a$ and $K$ be natural numbers with $a>0$. Heron's area
equation for sides $a,a,a$ and area $K$, in the form $16K^2=3a^4$, does not hold.

Source: J. Fricke, *On Heron Simplices and Integer Embedding*, §1.1, Proposition 1.1, p. 1,
[arXiv:math/0112239v1](https://arxiv.org/abs/math/0112239v1); the nonexistence of equilateral
Heron triangles is derived here. -/
public theorem not_equilateral_heron (a K : ℕ) (ha : 0 < a) : 16 * K ^ 2 ≠ 3 * a ^ 4 := by
  intro he
  have H : (16 : ℚ) * K ^ 2 = 3 * (a : ℚ) ^ 4 := by exact_mod_cast he
  have hsq : IsSquare ((3 : ℕ) : ℚ) := by
    refine ⟨4 * K / (a : ℚ) ^ 2, ?_⟩
    change (3 : ℚ) = _
    field_simp; nlinarith only [H]
  exact (by decide +kernel : ¬ IsSquare (3 : ℕ)) (Rat.isSquare_natCast_iff.mp hsq)

end MathlibExt.NumberTheory
