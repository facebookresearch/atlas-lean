/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Descent for generalized Pell equations

Multiplying a solution of `x ^ 2 - D y ^ 2 = c` by the conjugate `a - b √D` of a unit lowers
its second coordinate once that coordinate is large. A property of the small solutions that
multiplication by `a + b √D` preserves therefore holds for all nonnegative solutions
(`generalPell_induction`).
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Descent for a generalized Pell equation.** Let `a + b √D` be a unit, `a ^ 2 - D b ^ 2 = 1`
with `a > 1` and `b ≥ 0`, and let `B` be a bound satisfying the three inequalities `h₁`, `h₂`, `h₃`
for the equation `x ^ 2 - D y ^ 2 = c`. If a property `P` holds for the solutions with `0 ≤ y < B`
and is preserved by multiplication by `a + b √D`, then it holds for every solution with
`x, y ≥ 0`: multiplication by `a - b √D` maps a solution with `y ≥ B` to a solution with
smaller nonnegative `y`. -/
theorem generalPell_induction {D c a b : ℤ} {B : ℕ} {P : ℤ → ℤ → Prop}
    (hD : 0 < D) (ha : 1 < a) (hb : 0 ≤ b) (hu : a ^ 2 - D * b ^ 2 = 1)
    (h₁ : 0 ≤ D * B ^ 2 + a ^ 2 * c) (h₂ : 0 ≤ (B : ℤ) ^ 2 - b ^ 2 * c)
    (h₃ : 0 < 2 * (a - 1) * B ^ 2 + b ^ 2 * c)
    (base : ∀ j : Fin B, let y : ℤ := j.val
      let x := Int.sqrt (D * y ^ 2 + c)
      x ^ 2 - D * y ^ 2 = c → P x y)
    (step : ∀ x y, P x y → P (a * x + D * b * y) (b * x + a * y))
    (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x ^ 2 - D * y ^ 2 = c) : P x y := by
  by_cases h : y < B
  · have hbase := base ⟨y.toNat, by omega⟩
    have hsq : D * y ^ 2 + c = x * x := by linarith [sq x]
    simp only [Int.toNat_of_nonneg hy, hsq, Int.sqrt_eq, Int.natCast_natAbs,
      abs_of_nonneg hx] at hbase
    exact hbase he
  have hB : (B : ℤ) ^ 2 ≤ y ^ 2 := by gcongr; omega
  have hx' : D * b * y ≤ a * x := by
    apply le_of_sq_le_sq _ (mul_nonneg (by omega) hx)
    have hid : (a * x) ^ 2 - (D * b * y) ^ 2 = D * y ^ 2 + a ^ 2 * c := by
      linear_combination a ^ 2 * he + D * y ^ 2 * hu
    linarith [mul_le_mul_of_nonneg_left hB hD.le]
  have hy' : b * x ≤ a * y := by
    apply le_of_sq_le_sq _ (mul_nonneg (by omega) hy)
    have hid : (a * y) ^ 2 - (b * x) ^ 2 = y ^ 2 - b ^ 2 * c := by
      linear_combination y ^ 2 * hu - b ^ 2 * he
    linarith
  have hlt : (a - 1) * y < b * x := by
    apply lt_of_not_ge
    intro hge
    have hs := pow_le_pow_left₀ (mul_nonneg hb hx) hge 2
    have hid : (b * x) ^ 2 - ((a - 1) * y) ^ 2 = 2 * (a - 1) * y ^ 2 + b ^ 2 * c := by
      linear_combination b ^ 2 * he - y ^ 2 * hu
    linarith [mul_le_mul_of_nonneg_left hB (by omega : 0 ≤ 2 * (a - 1))]
  let u := a * x - D * b * y
  let v := a * y - b * x
  have hv : 0 ≤ v := sub_nonneg.mpr hy'
  have hvlt : v < y := by dsimp [v]; linarith
  have he' : u ^ 2 - D * v ^ 2 = c := by
    calc
      _ = (a ^ 2 - D * b ^ 2) * (x ^ 2 - D * y ^ 2) := by dsimp [u, v]; ring
      _ = c := by rw [hu, he, one_mul]
  have ih := generalPell_induction hD ha hb hu h₁ h₂ h₃ base step u v (sub_nonneg.mpr hx') hv he'
  have ex : a * u + D * b * v = x := by dsimp [u, v]; linear_combination x * hu
  have ey : b * u + a * v = y := by dsimp [u, v]; linear_combination y * hu
  simpa only [ex, ey] using step u v ih
termination_by y.toNat
decreasing_by omega

end MetaMathlibExt
