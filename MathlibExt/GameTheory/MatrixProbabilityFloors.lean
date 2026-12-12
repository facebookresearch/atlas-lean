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

/-! # Zero-sum matrix games with action-probability floors -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MatrixProbabilityFloors

open Finset

/-- **Unconstrained coordinates for probability floors.** Prescribe nonnegative minimum
probabilities $l_i$ on a finite action set with total $L<1$. A distribution $p$ exceeds
those floors coordinatewise exactly when it has the unique form $p_i=l_i+(1-L)x_i$ for
an ordinary probability distribution $x$. No division by individual floor weights is needed;
some or all floors may be zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, uses mixed strategies
on the simplex. The floor-constrained parameterization is proved here. -/
theorem coordinates {I : Type*} [Fintype I] (l p : I → ℝ) (L : ℝ) (sum : (∑ i, l i) = L)
    (room : L < 1) : ((∀ i, l i ≤ p i) ∧ (∑ i, p i) = 1) ↔
      ∃! x : I → ℝ, ((∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1) ∧ ∀ i, p i=l i + (1 - L) * x i := by
  have pos := sub_pos.mpr room; constructor
  · rintro ⟨ge, mass⟩; let x := fun i => (p i - l i) / (1 - L)
    refine ⟨x,⟨⟨fun i => div_nonneg (sub_nonneg.mpr (ge i)) pos.le, ?_⟩, ?_⟩, ?_⟩
    · dsimp [x]; rw [← sum_div, sum_sub_distrib, mass, sum, div_self pos.ne']
    · intro i; dsimp [x]; field_simp [pos.ne']; ring
    · intro y h; funext i; apply (eq_div_iff pos.ne').2; linarith [h.2 i]
  · rintro ⟨x,⟨⟨nn, mass⟩, eq⟩, _⟩; constructor
    · intro i; rw [eq]; linarith [mul_nonneg pos.le (nn i)]
    · simp_rw [eq]; rw [sum_add_distrib,← mul_sum, mass, sum]; ring

private def expected {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℝ)
    (x : I → ℝ) (y : J → ℝ) := ∑ i, x i*∑ j, y j * A i j

private theorem scaleSum {Z : Type*} [Fintype Z] (h g : Z → ℝ) (k : ℝ) :
    (∑ u, h u * (k * g u)) = k*∑ u, h u * g u := by
  rw [mul_sum]; apply sum_congr rfl; intro u _; ring

/-- **Residual payoff matrix.** In a finite two-player zero-sum game, let $l,m$ be the row
and column floor vectors and $a,b$ the residual masses left to choose freely. Under residual
strategies $x,y$, the actual probabilities are $l+ax$ and $m+by$. The ordinary reduced
matrix at $(i,j)$ has payoff $l^TAm+a(Am)_i+b(l^TA)_j+abA_{ij}$. Its expected payoff is
identical to that in the constrained game for every pair of residual strategies. Together
with unique residual coordinates this preserves all unilateral comparisons, including ties.
The identity also holds algebraically for signed inputs of the indicated unit residual sums.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 2.3.1, p. 37, states minimax for an
ordinary payoff matrix. The exact matrix for prescribed floors is proved here. -/
theorem reduction {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℝ)
    (l x : I → ℝ) (m y : J → ℝ) (a b : ℝ) (mx : (∑ i, x i) = 1) (my : (∑ j, y j) = 1) :
    let C := ∑ i, l i*∑ j, m j * A i j
    let M := fun i j => C + a * (∑ k, m k * A i k) + b * (∑ k, l k * A k j) + a * b * A i j
    (∑ i, (l i + a * x i)*∑ j, (m j + b * y j) * A i j) = ∑ i, x i*∑ j, y j * M i j := by
  intro C M
  have row (u z : I → ℝ) (v : J → ℝ) (t : ℝ) :
      expected A (fun i => u i + t * z i) v = expected A u v + t * expected A z v := by
    dsimp [expected]; rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  have col (u : I → ℝ) (v z : J → ℝ) (t : ℝ) :
      expected A u (fun j => v j + t * z j) = expected A u v + t * expected A u z := by
    dsimp [expected]; rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _
    simp_rw [add_mul, sum_add_distrib, mul_assoc,← mul_sum]; ring
  change expected A _ _ = expected M x y; rw [row, col, col]
  have cross : (∑ j, y j * (∑ i, l i * A i j)) = expected A l y := by
    dsimp [expected]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have one (i) : (∑ j, y j * M i j) =
      C + a * (∑ j, m j * A i j) + b * expected A l y + (a * b) * (∑ j, y j * A i j) := by
    dsimp only [M]; simp_rw [mul_add, sum_add_distrib]
    rw [← sum_mul,← sum_mul, my, one_mul, one_mul]
    rw [scaleSum y (fun j => ∑ k, l k * A k j) b, scaleSum y (A i) (a * b), cross]
  change expected A l m + b * expected A l y + a * (expected A x m + b * expected A x y) =
    ∑ i, x i*∑ j, y j * M i j
  simp_rw [one, mul_add, sum_add_distrib]; rw [← sum_mul,← sum_mul, mx, one_mul, one_mul]
  rw [scaleSum x (fun i => ∑ j, m j * A i j) a, scaleSum x (fun i => ∑ j, y j * A i j) (a * b)]
  change _ = expected A l m + a * expected A x m + b * expected A l y + (a * b) * expected A x y
  ring

/-- **Sharp loss of a one-sided safety guarantee.** Let $v$ bound from below the payoff of
a row strategy against each pure column. Forcing row floor mass $L$ onto actions with all
payoffs at least $s$ leaves a guarantee of $(1-L)v+Ls$. The loss cannot exceed $L(v-s)$.
It is attained by a two-action game with constant row payoffs $s,v$: forcing the low row
with probability $L$ and spending all residual mass on the high row pays exactly that amount.
Negating payoffs gives the corresponding upper guarantee for a minimizing player.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, defines safety values.
The floor-mass bound and its sharpness are proved here. -/
theorem guarantee {I J : Type*} [Fintype I] (A : I → J → ℝ) (l x : I → ℝ) (L s v : ℝ)
    (nn : ∀ i, 0 ≤ l i) (mass : (∑ i, l i) = L) (room : L ≤ 1) (floorA : ∀ i j, s ≤ A i j)
    (safe : ∀ j, v ≤ ∑ i, x i * A i j) :
    (∀ j, (1 - L) * v + L * s ≤ ∑ i, (l i + (1 - L) * x i) * A i j) ∧
    (∑ i : Bool, (if i then 1 - L else L) * (if i then v else s)) = (1 - L) * v + L * s := by
  refine ⟨?_, by simp⟩; intro j
  have low := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (floorA i j) (nn i))
  rw [← sum_mul, mass] at low
  simp_rw [add_mul, mul_assoc, sum_add_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (safe j) (sub_nonneg.mpr room)]

end MathlibExt.GameTheory.MatrixProbabilityFloors
