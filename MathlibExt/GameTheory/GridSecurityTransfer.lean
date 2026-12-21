/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Security bounds from one-sided action-grid comparisons -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GridSecurityTransfer

open Finset

/-- **Security transfer from a finite restriction.** Let a real payoff be defined on two
arbitrary nonempty action spaces represented on finite grids by chosen row and column actions.
A grid strategy pair has a common security level $v$. Every full row is bounded above, on
grid columns, by a grid row plus $a$; every full column is bounded below, on grid rows, by
a grid column minus $b$. Then the row mixture secures $v-b$ and the column mixture caps
payoffs at $v+a$ even off grid. The sum of the two rounding allowances bounds the deviation
gap. No uniform two-sided approximation, continuity or attainment of an off-grid optimum is
required; the probability weights are finite, nonnegative and normalized.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 2.7.1 and its proof, p. 48, use finite-grid
approximations for a continuous game on the unit square. The asymmetric transfer bound for
arbitrary action sets and its separate errors are proved here. -/
theorem transfer {X Y I J : Type*} [Fintype I] [Fintype J] (A : X → Y → ℝ)
    (r : I → X) (c : J → Y) (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (P : (∑ i, p i) = 1) (Q : (∑ j, q j) = 1)
    (v a b : ℝ) (row : ∀ j, v ≤ ∑ i, p i * A (r i) (c j))
    (col : ∀ i, (∑ j, q j * A (r i) (c j)) ≤ v)
    (roundX : ∀ x, ∃ i, ∀ j, A x (c j) ≤ A (r i) (c j) + a)
    (roundY : ∀ y, ∃ j, ∀ i, A (r i) (c j) - b ≤ A (r i) y) :
    (∀ y, v - b ≤ ∑ i, p i * A (r i) y) ∧ (∀ x, (∑ j, q j * A x (c j)) ≤ v + a) ∧
      ∀ x y, (∑ j, q j * A x (c j)) - (∑ i, p i * A (r i) y) ≤ a + b := by
  have lower (y : Y) : v - b ≤ ∑ i, p i * A (r i) y := by
    obtain ⟨j, h⟩ := roundY y
    have e := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i))
    simp_rw [mul_sub] at e; rw [sum_sub_distrib,← sum_mul, P, one_mul] at e; linarith [row j]
  have upper (x : X) : (∑ j, q j * A x (c j)) ≤ v + a := by
    obtain ⟨i, h⟩ := roundX x
    have e := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (h j) (hq j))
    simp_rw [mul_add] at e; rw [sum_add_distrib,← sum_mul, Q, one_mul] at e; linarith [col i]
  exact ⟨lower, upper, fun x y => by linarith [lower y, upper x]⟩

/-- **Mixed deviations and an off-grid security interval.** Suppose a row lottery guarantees
at least $L$ against every pure column, and a column lottery allows at most $U$ to any pure
row. Deviations by any independent finite lotteries have the same bounds. In particular the
increase in row payoff from a best unilateral deviation plus the decrease available to column
is at most $U-L$, because the common undeviated payoff cancels. This statement uses only the
pure-response functions and therefore also covers finite lotteries on infinite action spaces.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §2.2, equation (2.2), p. 37: the least value of $z^\top y$
over mixed $y$ is the least coordinate of $z$, so a bound on every pure response bounds every
finite mixture; this gives the first two conjuncts, and the third follows by adding them. -/
theorem lottery_bounds {X Y K H : Type*} [Fintype K] [Fintype H]
    (row : X → ℝ) (col : Y → ℝ) (L U : ℝ) (lo : ∀ y, L ≤ col y) (hi : ∀ x, row x ≤ U)
    (x : K → X) (p : K → ℝ) (hp : ∀ i, 0 ≤ p i) (P : (∑ i, p i) = 1)
    (y : H → Y) (q : H → ℝ) (hq : ∀ j, 0 ≤ q j) (Q : (∑ j, q j) = 1) :
    L ≤ ∑ j, q j * col (y j) ∧ (∑ i, p i * row (x i)) ≤ U ∧
      ∀ z : ℝ, ((∑ i, p i * row (x i)) - z) + (z-∑ j, q j * col (y j)) ≤ U - L := by
  have a := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (lo (y j)) (hq j))
  have b := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hi (x i)) (hp i))
  rw [← sum_mul, Q, one_mul] at a; rw [← sum_mul, P, one_mul] at b
  exact ⟨a, b, fun z => by linarith⟩

/-- **Both one-sided losses can be sharp in one game.** For any two nonnegative allowances
$a,b$, there is a three-by-three matrix whose restriction to row and column zero has payoff
zero. On this restriction, the row-response cap is attained at $a$ by switching rows and the
column-response floor at $-b$ by switching columns. All other pure responses satisfy the same
bounds, so the sum $a+b$ cannot be improved for general restricted strategies.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 2.7.1, p. 48, proves minimax using grid
approximations. This finite example attaining the two separate errors is constructed here. -/
theorem sharp (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ A : Fin 3 → Fin 3 → ℝ, A 0 0 = 0 ∧ IsGreatest (Set.range (fun i => A i 0)) a ∧
      IsLeast (Set.range (A 0)) (-b) := by
  let A := fun i j : Fin 3 => (if i=1 then a else 0) - (if j=2 then b else 0)
  refine ⟨A, by norm_num [A],⟨⟨1, by norm_num [A]⟩, ?_⟩,⟨⟨2, by norm_num [A]⟩, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [A, ha]
  · rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [A, hb]

end MathlibExt.GameTheory.GridSecurityTransfer
