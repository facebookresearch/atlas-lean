/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
import Mathlib.Tactic

/-!
# A zero-sum parity game with product stakes

The sign of the payment depends on the parity of the sum; the size of the payment is the
product of the two numbers. The expected payoff for independent lotteries therefore factors
into two signed means. The same calculation characterizes optimal play in rectangular games
whose payoff arrays are outer products and whose factors take both signs.
-/

@[expose] public section

open Matrix Convexity Finset
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP

namespace MathlibExt.GameTheory.ParityProduct

/-- **Parity payment with product stakes.** For nonnegative integer announcements $x,y$ the
row player receives the product $xy$ on an odd sum and pays it on an even sum. The column
player's gain is the negative of this amount. In particular a zero stake always yields zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.11, p. 51, specifies the product payment for the
two choices 2 and 3. Its extension to arbitrary nonnegative integer choices is defined here. -/
def payment (x y : ℕ) : ℝ := if (x + y) % 2 = 1 then (x : ℝ) * y else -((x : ℝ) * y)

private def signed (x : ℕ) : ℝ := if x % 2 = 0 then x else -(x : ℝ)

private theorem split_payment (x y : ℕ) : payment x y = signed x * (-signed y) := by
  unfold payment signed
  split_ifs <;> first | omega | ring

private theorem row {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (x : StdSimplex ℝ (Fin m))
    (j : Fin n) : (x.weights ᵥ* vecMulVec u v) j = (x.weights ⬝ᵥ u) * v j := by
  simp [vecMul, dotProduct, vecMulVec, sum_mul, mul_assoc]

private theorem col {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (y : StdSimplex ℝ (Fin n))
    (i : Fin m) : (vecMulVec u v *ᵥ y.weights) i = u i * (y.weights ⬝ᵥ v) := by
  simp [mulVec, dotProduct, vecMulVec, mul_sum, mul_comm, mul_assoc]

private theorem has_zero {m : ℕ} (u : Fin m → ℝ) {i j : Fin m} (hi : u i < 0) (hj : 0 < u j) :
    ∃ x : StdSimplex ℝ (Fin m), x.weights ⬝ᵥ u = 0 := by
  have pos : 0 < u j - u i := sub_pos.mpr (hi.trans hj)
  let s := u j / (u j - u i)
  let t := -u i / (u j - u i)
  have hs : 0 ≤ s := div_nonneg hj.le pos.le
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hi.le) pos.le
  have hsum : s + t = 1 := by dsimp [s, t]; field_simp; ring
  refine ⟨StdSimplex.duple i j hs ht hsum, ?_⟩
  rw [StdSimplex.weights_duple]; simp [dotProduct, add_mul, sum_add_distrib, Finsupp.single_apply,
    ite_mul, s, t]; field_simp; ring

/-- **Zero-mean lotteries in games with payoff equal to a product.** In a finite rectangular
zero-sum game with payoff $u_i v_j$, suppose each of the two real lists takes a strictly
negative and a strictly positive value. Then the game has value zero. A row lottery is maximin
exactly when its mean of $u$ is zero, and a column lottery is minimax exactly when its mean of
$v$ is zero. These conditions allow multiple different lotteries on larger action sets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.11, p. 51, asks for the value and optimal play
in a particular two-choice parity game. The general outer-product characterization for two
sign-changing lists is proved here. -/
theorem optimal_iff_zero_mean {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : ∃ i j, u i < 0 ∧ 0 < u j) (hv : ∃ i j, v i < 0 ∧ 0 < v j)
    (x : StdSimplex ℝ (Fin m)) (y : StdSimplex ℝ (Fin n)) :
    matrixGameValue (vecMulVec u v) = 0 ∧
      (IsMaximinStrategy (vecMulVec u v) x ↔ x.weights ⬝ᵥ u = 0) ∧
      (IsMinimaxStrategy (vecMulVec u v) y ↔ y.weights ⬝ᵥ v = 0) := by
  obtain ⟨i, j, hi, hj⟩ := hu
  obtain ⟨a, b, ha, hb⟩ := hv
  obtain ⟨p, hp⟩ := has_zero u hi hj
  obtain ⟨q, hq⟩ := has_zero v ha hb
  have val := (matrixGameValue_eq_of_certificate (A := vecMulVec u v) p q (t := 0)
    (by intro k; simp [row, hp]) (by intro k; simp [col, hq])).1
  refine ⟨val, ?_, ?_⟩
  · rw [isMaximinStrategy_iff (Fin.pos i) (Fin.pos a), val]; simp only [row]
    constructor
    · intro h; rcases lt_trichotomy (x.weights ⬝ᵥ u) 0 with hlt | eq | hgt
      · exact False.elim ((not_lt_of_ge (h b)) (mul_neg_of_neg_of_pos hlt hb))
      · exact eq
      · exact False.elim ((not_lt_of_ge (h a)) (mul_neg_of_pos_of_neg hgt ha))
    · intro h k; simp [h]
  · rw [isMinimaxStrategy_iff (Fin.pos i) (Fin.pos a), val]; simp only [col]
    constructor
    · intro h; rcases lt_trichotomy (y.weights ⬝ᵥ v) 0 with hlt | eq | hgt
      · exact False.elim ((not_lt_of_ge (h i)) (mul_pos_of_neg_of_neg hi hlt))
      · exact eq
      · exact False.elim ((not_lt_of_ge (h j)) (mul_pos hj hgt))
    · intro h k; simp [h]

/-- **Value and optimal lotteries when the announcements are two and three.** Index the
choices $2,3$ by $0,1$. For a simultaneous zero-sum game with an odd sum paying the product to
the row player and an even sum taking the product from that player, the matrix has rows
$(-4,6)$ and $(6,-9)$, and its value is zero. Each player is optimal precisely when choosing
$2$ with probability $3/5$ (and therefore $3$ with probability $2/5$).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.11, p. 51, gives the game rules and asks for its
matrix, value and optimal strategies. The matrix calculation, value and uniqueness statements
are proved here. -/
theorem two_three_solution (x y : StdSimplex ℝ (Fin 2)) :
    let A := Matrix.of fun (i j : Fin 2) => payment (i.val + 2) (j.val + 2)
    A = !![-4, 6; 6, -9] ∧ matrixGameValue A = 0 ∧
      (IsMaximinStrategy A x ↔ x.weights 0 = 3 / 5) ∧
      (IsMinimaxStrategy A y ↔ y.weights 0 = 3 / 5) := by
  intro A
  let u := ![(2 : ℝ), -3]
  let v := ![(-2 : ℝ), 3]
  have mat : A = !![-4, 6; 6, -9] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, payment]
  have outer : A = vecMulVec u v := by
    ext i j; change payment (i.val + 2) (j.val + 2) = _; rw [split_payment]
    fin_cases i <;> fin_cases j <;> norm_num [signed, u, v, vecMulVec]
  have h := optimal_iff_zero_mean u v ⟨1, 0, by norm_num [u]⟩ ⟨0, 1, by norm_num [v]⟩ x y
  have tx := x.total_of_fintype; have ty := y.total_of_fintype
  simp only [Fin.sum_univ_two] at tx ty
  refine ⟨mat, outer ▸ h.1, ?_, ?_⟩
  · rw [outer, h.2.1, vec2_dotProduct]
    change (x.weights 0 * 2 + x.weights 1 * (-3) = 0) ↔ _
    constructor <;> intro eq <;> linarith
  · rw [outer, h.2.2, vec2_dotProduct]
    change (y.weights 0 * (-2) + y.weights 1 * 3 = 0) ↔ _
    constructor <;> intro eq <;> linarith

end MathlibExt.GameTheory.ParityProduct
