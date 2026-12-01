/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.CircuitArray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small computations for the one-variable circuit array

We compute three entries of the one-variable array directly by reducing the grid. For triangles
whose right and base edges coincide, we also give the perimeter and two interior edge reductions
with repeated arguments.

## References

* Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the Rows
  of the Circuit Array*, The Fibonacci Quarterly 62 (2024), no. 4, 290–304, Section 2 and Table 2.
-/

namespace MetaMathlibExt

/-- **Reduction with matching right and base edges.** For triangles $t, u$ whose right and base
edges agree, let $a$ be the bottom-right arm of $t$ and $b$ the top arm of $u$, computed from
the left and right edge values. These give the left and right reductions with $u$ repeated;
the left-perimeter function with $t$ repeated is twice its top arm. -/
public theorem circuitReduction_of_right_eq_base {K : Type*} [Field K] (t u : CircuitEdge → K)
    (ht : t .right = t .base) (hu : u .right = u .base) :
    let a := t .right * t .right / (t .left + t .right + t .right)
    let b := u .left * u .right / (u .left + u .right + u .right)
    circuitPerimeter t t = 2 * (t .left * t .right / (t .left + t .right + t .right)) ∧
      circuitLeftEdge t u u = (a * b + b * b + b * a) / a ∧
      circuitRightEdge t u u = (b * a + a * b + b * b) / b := by
  simp only [circuitPerimeter, circuitLeftEdge, circuitRightEdge, circuitY, circuitTopArm,
    circuitLeftArm, circuitRightArm, circuitDelta, ← ht, ← hu, two_mul]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [add_comm, add_left_comm, mul_comm]

local notation "x" => (RatFunc.X : RatFunc ℚ)
local notation "z" => ((x - 3) / x)
local notation "β" => (fun m : ℕ => ite (m = 1) (some z) none)
local notation "p" => (2 * (x - 3) / (3 * x - 3))
local notation "q" => ((3 * x - 1) / (3 * x - 3))
local notation "f" => ((3 * x - 1) / (3 * x))

private def pairedTriangle (l r : RatFunc ℚ) : CircuitEdge → RatFunc ℚ
  | .left => l
  | .right | .base => r

private theorem firstTriangle (r : ℕ) (hr : 2 ≤ r) :
    circuitGrid β 1 r 1 = pairedTriangle z 1 := by
  funext e
  cases e with
  | left => rfl
  | right => exact (circuitGrid_eq_one β 1).2.1 r 1 le_rfl hr
  | base => exact (circuitGrid_eq_one β 1).2.2 r 1 le_rfl (by omega)

private theorem firstColumnTwo (r : ℕ) (hr : 3 ≤ r) :
    circuitGrid β 2 r 1 = pairedTriangle p q := by
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hx1 : x - 1 ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℚ))
  have hd : 3 * x - 3 ≠ 0 := by
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    exact mul_ne_zero (by norm_num) hx1
  have hden : z + 1 + 1 = (3 * x - 3) / x := by field_simp; ring
  have hden' : 2 + z = (3 * x - 3) / x := by field_simp; ring
  have hright : circuitRightEdge (pairedTriangle z 1) (fun _ => 1) (fun _ => 1) = q := by
    norm_num [circuitRightEdge, circuitTopArm, circuitLeftArm, circuitRightArm, circuitDelta,
      circuitY, pairedTriangle, hden']
    field_simp
    ring
  funext e
  cases e with
  | left =>
    change circuitPerimeter (circuitGrid β 1 r 1) (circuitGrid β 1 (r + 1) 1) = p
    rw [firstTriangle r (by omega), firstTriangle (r + 1) (by omega)]
    rw [(circuitReduction_of_right_eq_base _ (pairedTriangle z 1) rfl rfl).1]
    simp only [pairedTriangle, mul_one, hden]
    field_simp
  | right =>
    rw [circuitGrid_succ_right _ _ _ _ (by omega), firstTriangle r (by omega),
      circuitGrid_eq_one_fun β 1 r 2 (by omega) (by omega),
      circuitGrid_eq_one_fun β 1 (r + 1) 2 (by omega) (by omega)]
    exact hright
  | base =>
    rw [circuitGrid_succ_base, firstTriangle (r + 1) (by omega),
      circuitGrid_eq_one_fun β 1 (r + 2) 2 (by omega) (by omega),
      circuitGrid_eq_one_fun β 1 (r + 1) 2 (by omega) (by omega)]
    exact hright

private theorem secondColumnTwo (r : ℕ) (hr : 4 ≤ r) :
    circuitGrid β 2 r 2 = pairedTriangle f 1 := by
  funext e
  cases e with
  | left =>
    rw [circuitGrid_succ_left _ _ _ _ (by omega), firstTriangle r (by omega),
      circuitGrid_eq_one_fun β 1 r 2 (by omega) (by omega),
      circuitGrid_eq_one_fun β 1 (r + 1) 2 (by omega) (by omega)]
    have hx : x ≠ 0 := RatFunc.X_ne_zero
    have hx1 : x - 1 ≠ 0 := by
      simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℚ))
    have hd : 3 * x - 3 ≠ 0 := by
      rw [show 3 * x - 3 = 3 * (x - 1) by ring]
      exact mul_ne_zero (by norm_num) hx1
    have hden : 2 + z = (3 * x - 3) / x := by field_simp; ring
    norm_num [circuitLeftEdge, circuitTopArm, circuitLeftArm, circuitRightArm, circuitDelta,
      circuitY, pairedTriangle, hden]
    field_simp
    ring
  | right => exact (circuitGrid_eq_one β 2).2.1 r 2 le_rfl hr
  | base => exact (circuitGrid_eq_one β 2).2.2 r 2 le_rfl (by omega)

/-- **Three small entries of the one-variable circuit array.** The diagonal entry in column $2$,
the interior left entry in row $2$ and column $3$, and the right entry in row $1$ and column $2$
have the rational-function values shown in Table 2. -/
public theorem circuitArrayX_small_entries :
    circuitArrayX 2 2 = p ∧ circuitArrayX 2 3 = (78 * x ^ 2 - 72 * x + 26) / (9 * x - 1) ^ 2 ∧
      circuitArrayX 1 2 = q := by
  refine ⟨?_, ?_, ?_⟩
  · change circuitGrid β 2 3 1 .left = p
    rw [firstColumnTwo 3 (by omega)]
    rfl
  · change circuitGrid β 3 5 2 .left = _
    rw [circuitGrid_succ_left β 2 5 2 (by omega), firstColumnTwo 5 (by omega),
      secondColumnTwo 5 (by omega), secondColumnTwo 6 (by omega)]
    rw [(circuitReduction_of_right_eq_base _ _ rfl rfl).2.1]
    have hx : x ≠ 0 := RatFunc.X_ne_zero
    have hlinear (n : ℕ) : (n : RatFunc ℚ) * x - 1 ≠ 0 := by
      have hp : (n : Polynomial ℚ) * Polynomial.X - 1 ≠ 0 := by
        intro h
        simpa using congrArg (Polynomial.eval 0) h
      simpa only [map_sub, map_mul, map_natCast, map_one, RatFunc.algebraMap_X] using
        RatFunc.algebraMap_ne_zero hp
    have h₁ : x - 1 ≠ 0 := by simpa using hlinear 1
    have h₃ : 3 * x - 1 ≠ 0 := by simpa using hlinear 3
    have h₉ : 9 * x - 1 ≠ 0 := by simpa using hlinear 9
    have hd : 3 * x - 3 ≠ 0 := by
      rw [show 3 * x - 3 = 3 * (x - 1) by ring]
      exact mul_ne_zero (by norm_num) h₁
    simp only [pairedTriangle, mul_one]
    rw [show p + q + q = 8 / 3 by field_simp; ring,
      show f + 1 + 1 = (9 * x - 1) / (3 * x) by field_simp; ring]
    field_simp
    ring
  · change circuitGrid β 2 3 1 .right = q
    rw [firstColumnTwo 3 (by omega)]
    rfl

end MetaMathlibExt
