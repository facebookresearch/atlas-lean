/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.CircuitArray
import MathlibExt.NumberTheory.Recurrences.CircuitArrayXColumnRecursion
import MathlibExt.NumberTheory.Recurrences.CircuitArrayXRowOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small computations for the one-variable circuit array

We compute three entries of the one-variable array directly by reducing the grid. For triangles
whose right and base edges coincide, we also give the perimeter and two interior edge reductions
with repeated arguments. For columns $s \ge 2$, the row-two closed form follows by applying
that left-edge reduction to the previous column and using the closed forms for rows zero and
one. At $s = 2$, Corollary 4.6 yields the diagonal entry of Table 2 after cancellation, rather
than the first fraction printed in Remark 4.7.

## References

* Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the Rows
  of the Circuit Array*, The Fibonacci Quarterly 62 (2024), no. 4, 290–304, Section 2 and Table 2,
  Proposition 4.1(ii) (pp. 297–298), and Corollary 4.6 and Remark 4.7 (p. 299).
  <https://www.fq.math.ca/Papers/62-4/hendel08232024rev2.pdf>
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

-- A linear numerator with constant coefficient −1 cannot vanish in ℚ(X).
private theorem linear_sub_one_ne_zero (n : ℕ) : (n : RatFunc ℚ) * x - 1 ≠ 0 := by
  have hp : (n : Polynomial ℚ) * Polynomial.X - 1 ≠ 0 := by
    intro h
    simpa using congrArg (Polynomial.eval 0) h
  simpa only [map_sub, map_mul, map_natCast, map_one, RatFunc.algebraMap_X] using
    RatFunc.algebraMap_ne_zero hp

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
    have h₁ : x - 1 ≠ 0 := by simpa using linear_sub_one_ne_zero 1
    have h₃ : 3 * x - 1 ≠ 0 := by simpa using linear_sub_one_ne_zero 3
    have h₉ : 9 * x - 1 ≠ 0 := by simpa using linear_sub_one_ne_zero 9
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

-- With y = 9^k X, absorb the factor 1/3 into the denominator of the closed form.
private noncomputable def rowTwoClosed (k : ℕ) : RatFunc ℚ :=
  let y := (9 : RatFunc ℚ) ^ k * x
  (9 * 9 ^ k - 3 - 8 * (2 * (k : RatFunc ℚ) + 1) * y + 3 * y ^ 2 - y * x) /
    (3 * (y - 1) ^ 2)

-- The two equal right edges in the row-two triangle have this value in column k + 2.
private noncomputable def rowTwoRight (y : RatFunc ℚ) : RatFunc ℚ :=
  (3 * y - 1) / (3 * (y - 1))

-- The cleared sum of the three edges has nonzero constant coefficient 9 * 9^k - 1.
private theorem rowTwo_edge_sum_ne_zero (k : ℕ)
    (h : (9 : RatFunc ℚ) ^ k * x - 1 ≠ 0) :
    let y := (9 : RatFunc ℚ) ^ k * x
    rowTwoClosed k + rowTwoRight y + rowTwoRight y ≠ 0 := by
  dsimp only
  let P : Polynomial ℚ := (9 : Polynomial ℚ) ^ k * Polynomial.X
  have hp : (9 : Polynomial ℚ) * 9 ^ k - 1 - 16 * ((k : Polynomial ℚ) + 1) * P +
      9 * P ^ 2 - P * Polynomial.X ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval 0) he
    simp [P] at h0
    have hk : (1 : ℚ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hn := RatFunc.algebraMap_ne_zero hp
  simp only [P, map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one,
    RatFunc.algebraMap_X] at hn
  intro hz
  apply hn
  dsimp only [rowTwoClosed, rowTwoRight] at hz
  field_simp at hz
  linear_combination hz

-- In the interior step, the right and base edges match in each input triangle.
-- Cancellation of the common numerator 3y - 1 in the two star arms yields a linear
-- recurrence in the preceding row-two entry l, with denominator (9y - 1)^2.
private theorem rowTwo_left_value (l y : RatFunc ℚ) (hy : y ≠ 0) (h₁ : y - 1 ≠ 0)
    (h₃ : 3 * y - 1 ≠ 0)
    (hsum : l + rowTwoRight y + rowTwoRight y ≠ 0) :
    let t := pairedTriangle l (rowTwoRight y)
    let u := pairedTriangle ((3 * y - 1) / (3 * y)) 1
    circuitLeftEdge t u u = (9 * (y - 1) ^ 2 * l + 8 * (3 * y - 1) ^ 2) / (9 * y - 1) ^ 2 := by
  dsimp only
  rw [(circuitReduction_of_right_eq_base _ _ rfl rfl).2.1]
  simp only [pairedTriangle, mul_one]
  have hb : (3 * y - 1) / (3 * y) / ((3 * y - 1) / (3 * y) + 1 + 1) =
      (3 * y - 1) / (9 * y - 1) := by
    rw [show (3 * y - 1) / (3 * y) + 1 + 1 = (9 * y - 1) / (3 * y) by field_simp; ring]
    field_simp
  rw [hb]
  let r := rowTwoRight y
  let b := (3 * y - 1) / (9 * y - 1)
  let a := r * r / (l + r + r)
  have hr : r ≠ 0 := div_ne_zero h₃ (mul_ne_zero (by norm_num) h₁)
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero hr hr) hsum
  change (a * b + b * b + b * a) / a = _
  calc
    _ = 2 * b + b * b / a := by field_simp; ring
    _ = 2 * b + b * b * (l + r + r) / (r * r) := by rw [show a = r * r / (l + r + r) by rfl,
      div_div_eq_mul_div]
    _ = _ := by
      dsimp only [b, r, rowTwoRight]
      field_simp
      ring

private theorem rowTwo_eq (k : ℕ) : circuitArrayX 2 (k + 2) = rowTwoClosed k := by
  induction k with
  | zero =>
    rw [circuitArrayX_small_entries.1]
    have h₁ : x - 1 ≠ 0 := by simpa using linear_sub_one_ne_zero 1
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    norm_num [rowTwoClosed]
    field_simp
    ring
  | succ k ih =>
    let y := (9 : RatFunc ℚ) ^ k * x
    have hy : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) RatFunc.X_ne_zero
    have h₁ : y - 1 ≠ 0 := by
      simpa only [y, Nat.cast_pow, Nat.cast_ofNat] using linear_sub_one_ne_zero (9 ^ k)
    have h₃ : 3 * y - 1 ≠ 0 := by
      simpa only [y, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
        linear_sub_one_ne_zero (3 * 9 ^ k)
    have h₉ : 9 * y - 1 ≠ 0 := by
      simpa only [y, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
        linear_sub_one_ne_zero (9 * 9 ^ k)
    have hr : circuitArrayX 1 (k + 2) = rowTwoRight y := by
      rw [circuitArrayX_row_one _ (by omega), show ((↑(k + 2) : ℤ) - 2) = (k : ℤ) by omega,
        zpow_natCast]
      dsimp only [rowTwoRight, y]
      congr 1 <;> ring
    have hf : circuitArrayX 0 (k + 2) = (3 * y - 1) / (3 * y) := by
      rw [(circuitArrayX_row_zero _ (by omega)).1,
        show ((↑(k + 2) : ℤ) - 2) = (k : ℤ) by omega, zpow_natCast]
      simp only [y, mul_assoc]
    have hstep : circuitArrayX 2 (k + 3) =
        circuitLeftEdge (pairedTriangle (circuitArrayX 2 (k + 2)) (circuitArrayX 1 (k + 2)))
          (pairedTriangle (circuitArrayX 0 (k + 2)) 1)
          (pairedTriangle (circuitArrayX 0 (k + 2)) 1) :=
      circuitArrayX_inductive.2.1 2 (k + 3) le_rfl (by omega)
    change circuitArrayX 2 (k + 3) = rowTwoClosed (k + 1)
    rw [hstep, ih, hr, hf, rowTwo_left_value _ y hy h₁ h₃ (rowTwo_edge_sum_ne_zero k h₁)]
    simp only [rowTwoClosed, pow_succ (9 : RatFunc ℚ) k, Nat.cast_add, Nat.cast_one]
    rw [show (9 : RatFunc ℚ) ^ k * 9 * x = 9 * y by dsimp only [y]; ring]
    change (9 * (y - 1) ^ 2 * (_ / (3 * (y - 1) ^ 2)) + 8 * (3 * y - 1) ^ 2) / _ = _
    field_simp
    ring

/-- **Row two of the one-variable circuit array.** For every natural number $s \ge 2$, the
one-variable circuit array $C^X$, with entries in the field $\mathbb{Q}(X)$ of rational functions
over $\mathbb{Q}$, satisfies
$C^X_{2,s} = (c_{2,0}(s) - c_{2,1}(s) X + c_{2,2}(s) X^2)/(9^{s-2} X - 1)^2$, where
$c_{2,0}(s) = 27 \cdot 9^{s-3} - 1$, $c_{2,1}(s) = 24(2s - 3) \cdot 9^{s-3}$ and
$c_{2,2}(s) = 81 \cdot 81^{s-3} - 3 \cdot 9^{s-3}$, with integer exponents (so $9^{s-3} = 1/9$
and $81^{s-3} = 1/81$ when $s = 2$).

The printed $c_{2,2}(X^2)$ is read as $c_{2,2}(s) X^2$, as in Remark 4.7.

Source: Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the
Rows of the Circuit Array*, Fibonacci Quarterly 62 (2024), Article 62-4/hendel08232024rev2,
Corollary 4.6 (`fq-2024-hendel08232024rev2-cor-4.6`). -/
public theorem circuitArrayX_row_two (s : ℕ) (hs : 2 ≤ s) :
    circuitArrayX 2 s =
      ((27 * 9 ^ ((s : ℤ) - 3) - 1) - 24 * (2 * (s : RatFunc ℚ) - 3) * 9 ^ ((s : ℤ) - 3) * RatFunc.X
          + (81 * 81 ^ ((s : ℤ) - 3) - 3 * 9 ^ ((s : ℤ) - 3)) * RatFunc.X ^ 2) /
        (9 ^ ((s : ℤ) - 2) * RatFunc.X - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have h₈₁ : (81 : RatFunc ℚ) ^ k = ((9 : RatFunc ℚ) ^ k) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [rowTwo_eq, show (↑(k + 2) : ℤ) - 3 = (k : ℤ) - 1 by omega,
    show (↑(k + 2) : ℤ) - 2 = (k : ℤ) by omega]
  simp only [rowTwoClosed, zpow_sub₀ (show (9 : RatFunc ℚ) ≠ 0 by norm_num),
    zpow_sub₀ (show (81 : RatFunc ℚ) ≠ 0 by norm_num), zpow_natCast, zpow_one, h₈₁,
    Nat.cast_add, Nat.cast_ofNat]
  rw [← div_div]
  congr 1
  ring

end MetaMathlibExt
