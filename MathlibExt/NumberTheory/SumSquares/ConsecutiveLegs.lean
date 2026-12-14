/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumerate every square sum of two consecutive squares

## References

* [OEIS A001653](https://oeis.org/A001653), Comments, on consecutive-leg Pythagorean triples and the negative Pell equation.
-/

namespace SumSquares

/-- **The consecutive-leg recurrence.** Starting at $(0,1)$, send a shorter leg and hypotenuse
$(a,c)$ to $(3a+2c+1,4a+3c+2)$. In negative Pell coordinates $(2a+1,c)$ this is multiplication
by $3+2\sqrt2$.

Source: [OEIS A001653](https://oeis.org/A001653), Comments on the consecutive-leg triangles and
$(2a+1)^2-2c^2=-1$; the paired recurrence follows by multiplying the Pell coordinates. -/
@[expose] public def consecutiveLegPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => let (a, c) := consecutiveLegPair n; (3 * a + 2 * c + 1, 4 * a + 3 * c + 2)

private lemma generated (n : ℕ) : (consecutiveLegPair n).1 ^ 2 +
    ((consecutiveLegPair n).1 + 1) ^ 2 = (consecutiveLegPair n).2 ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [consecutiveLegPair]; nlinarith only [ih]

/-- **Exhaustion of the consecutive-leg Pythagorean triples.** For nonnegative integers $a,c$,
$a^2+(a+1)^2=c^2$ if and only if $(a,c)$ occurs in the consecutive-leg recurrence. The seed
$(0,1)$ accounts for the degenerate case; every other pair gives a positive triangle.

Source: [OEIS A001653](https://oeis.org/A001653), Comments on the characterization by the
negative Pell equation and Formula for its hypotenuses. The descent is expressed in the leg
and hypotenuse coordinates. -/
public theorem consecutive_sq_sum_iff (a c : ℕ) : a ^ 2 + (a + 1) ^ 2 = c ^ 2 ↔
    ∃ n, consecutiveLegPair n = (a, c) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction c using Nat.strong_induction_on generalizing a with
    | ind c ih =>
      by_cases ha : a = 0
      · subst a; have hc : c = 1 := by nlinarith
        exact ⟨0, by rw [hc]; rfl⟩
      have ha₀ : 0 < a := Nat.pos_of_ne_zero ha
      have h₁ : 2 * c ≤ 3 * a + 1 := by
        by_contra! H
        have hh := Nat.mul_self_le_mul_self (show 3 * a + 2 ≤ 2 * c by omega)
        nlinarith
      have h₂ : 4 * a + 2 ≤ 3 * c := by
        by_contra! H
        have hh := Nat.mul_self_le_mul_self (show 3 * c ≤ 4 * a + 1 by omega)
        nlinarith
      have h₃ : c < 2 * a + 1 := by
        by_contra! H; have hh := Nat.mul_self_le_mul_self H; nlinarith
      let A := 3 * a + 1 - 2 * c
      let C := 3 * c - (4 * a + 2)
      have hA : A + 2 * c = 3 * a + 1 := Nat.sub_add_cancel h₁
      have hC : C + (4 * a + 2) = 3 * c := Nat.sub_add_cancel h₂
      have hp : A ^ 2 + (A + 1) ^ 2 = C ^ 2 := by
        zify at hA hC h ⊢
        have hAz : (A : ℤ) = 3 * a + 1 - 2 * c := by linarith
        have hCz : (C : ℤ) = 3 * c - (4 * a + 2) := by linarith
        rw [hAz, hCz]; nlinarith only [h]
      obtain ⟨n, hn⟩ := ih C (by omega) A hp
      exact ⟨n + 1, by simp only [consecutiveLegPair, hn, Prod.mk.injEq]; omega⟩
  · rintro ⟨n, hn⟩; simpa [hn] using generated n

end SumSquares
