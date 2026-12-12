/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# A safe row in a zero-sum matrix game

Two rows pay off only on a matching column, while the third pays a constant against both.
A safe row may be the only optimal action, while the minimizing player can have a whole interval
of optimal randomized strategies and no optimal pure action.
-/

@[expose] public section

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP

namespace MathlibExt.GameTheory.SafeRow

/-- **Diagonal prizes with a constant outside option.** The row player maximizes, the column
player minimizes. Row zero receives $a$ against column zero, row one receives $b$ against
column one, and the off-diagonal entries of these rows are zero. Row two receives $c$ against
either column.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.5, p. 50, supplies the table with diagonal
prizes 3 and constant payment 2. The family parameterized by three real payoffs is defined here. -/
def game (a b c : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := !![a, 0; 0, b; c, c]

private theorem row0 (a b c : ℝ) (x : StdSimplex ℝ (Fin 3)) :
    (x.weights ᵥ* game a b c) 0 = a * x.weights 0 + c * x.weights 2 := by
  simp [game, vecMul, dotProduct, Fin.sum_univ_three, mul_comm]

private theorem row1 (a b c : ℝ) (x : StdSimplex ℝ (Fin 3)) :
    (x.weights ᵥ* game a b c) 1 = b * x.weights 1 + c * x.weights 2 := by
  simp [game, vecMul, dotProduct, Fin.sum_univ_three, mul_comm]

private theorem cols (a b c : ℝ) (y : StdSimplex ℝ (Fin 2)) :
    game a b c *ᵥ y.weights = ![a * y.weights 0, b * y.weights 1, c] := by
  have h := y.total_of_fintype; simp only [Fin.sum_univ_two] at h
  ext i; fin_cases i <;> simp [game, mulVec, dotProduct, Fin.sum_univ_two, ← mul_add, h]

private theorem threshold (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    matrixGameValue (game a b c) = max (a * b / (a + b)) c := by
  let k := a * b / (a + b)
  let s := b / (a + b)
  let t := a / (a + b)
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have den : a + b ≠ 0 := (add_pos ha hb).ne'
  have st : s + t = 1 := by dsimp [s, t]; field_simp; ring
  have first : a * s = k := by dsimp [s, k]; ring
  have second : b * t = k := by dsimp [t, k]; ring
  let y : StdSimplex ℝ (Fin 2) := StdSimplex.ofWeights ![s, t]
    (fun i => by fin_cases i <;> simp [hs.le, ht.le]) (by simpa [Fin.sum_univ_two] using st)
  have upper (i : Fin 3) : (game a b c *ᵥ y.weights) i ≤ max k c := by
    rw [cols]; fin_cases i <;> simp [y, first, second]
  by_cases hc : k ≤ c
  · let x : StdSimplex ℝ (Fin 3) := .single 2
    apply (matrixGameValue_eq_of_certificate (A := game a b c) x y (t := max k c) ?_ upper).1
    intro j; fin_cases j
    · change max k c ≤ (x.weights ᵥ* game a b c) 0
      rw [row0]; simp [x, StdSimplex.single, max_eq_right hc]
    · change max k c ≤ (x.weights ᵥ* game a b c) 1
      rw [row1]; simp [x, StdSimplex.single, max_eq_right hc]
  · let x : StdSimplex ℝ (Fin 3) := StdSimplex.ofWeights ![s, t, 0]
      (fun i => by fin_cases i <;> simp [hs.le, ht.le]) (by simpa [Fin.sum_univ_three] using st)
    apply (matrixGameValue_eq_of_certificate (A := game a b c) x y (t := max k c) ?_ upper).1
    intro j; fin_cases j <;> simp [row0, row1, x, max_eq_left (le_of_not_ge hc), first, second]

/-- **Optimal lotteries with a safe row.** If both diagonal prizes $a,b$ are positive and the
safe prize is any real $c$, the value is $V=\max(c,ab/(a+b))$. A row lottery is optimal if
and only if it earns exactly $V$ against each pure column. A column lottery with probability
$q$ of its first action is optimal exactly when $1-V/b\le q\le V/a$, subject to $0\le q\le1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.5, p. 50, asks for all optimal strategies with
prizes $(3,3,2)$. The formula for arbitrary positive diagonal prizes and arbitrary real safe
payoff, including equality at the switching threshold, is proved here. -/
theorem optimal_lotteries (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x : StdSimplex ℝ (Fin 3)) (y : StdSimplex ℝ (Fin 2)) :
    let V := max (a * b / (a + b)) c
    matrixGameValue (game a b c) = V ∧ (IsMaximinStrategy (game a b c) x ↔
      a * x.weights 0 + c * x.weights 2 = V ∧ b * x.weights 1 + c * x.weights 2 = V) ∧
      (IsMinimaxStrategy (game a b c) y ↔ 1 - V / b ≤ y.weights 0 ∧ y.weights 0 ≤ V / a) := by
  intro V
  have hv := threshold a b c ha hb; refine ⟨hv, ?_, ?_⟩
  · rw [isMaximinStrategy_iff (by decide) (by decide), hv]; change (∀ j, V ≤ _) ↔ _
    constructor
    · intro h; have hl := h 0; have hr := h 1; rw [row0] at hl; rw [row1] at hr
      have total := x.total_of_fintype; simp only [Fin.sum_univ_three] at total
      have ac : c ≤ V := le_max_right _ _
      have ak : a * b ≤ V * (a + b) :=
        (div_le_iff₀ (add_pos ha hb)).mp (le_max_left _ _)
      have leftover : 0 ≤ 1 - x.weights 2 := by linarith [x.weights_nonneg 0, x.weights_nonneg 1]
      have bound : b * (a * x.weights 0 + c * x.weights 2) + a * (b * x.weights 1 + c * x.weights 2)
          ≤ (a + b) * V := by
        have ex : x.weights 0 + x.weights 1 = 1 - x.weights 2 := by linarith
        calc
          _ = a * b * (x.weights 0 + x.weights 1) + (a + b) * (c * x.weights 2) := by ring
          _ ≤ V * (a + b) * (1 - x.weights 2) + (a + b) * (V * x.weights 2) := by
            rw [ex]; exact add_le_add (mul_le_mul_of_nonneg_right ak leftover)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ac (x.weights_nonneg 2))
                (add_pos ha hb).le)
          _ = _ := by ring
      constructor
      · apply le_antisymm _ hl; by_contra! lt
        nlinarith [mul_lt_mul_of_pos_left lt hb, mul_le_mul_of_nonneg_left hr ha.le]
      · apply le_antisymm _ hr; by_contra! lt
        nlinarith [mul_lt_mul_of_pos_left lt ha, mul_le_mul_of_nonneg_left hl hb.le]
    · rintro ⟨hl, hr⟩ j; fin_cases j
      · exact (row0 a b c x).symm ▸ hl.ge
      · exact (row1 a b c x).symm ▸ hr.ge
  · rw [isMinimaxStrategy_iff (by decide) (by decide), hv]; change (∀ i, _ ≤ V) ↔ _
    have total := y.total_of_fintype; simp only [Fin.sum_univ_two] at total
    have equal : y.weights 1 = 1 - y.weights 0 := by linarith
    simp only [cols, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true, equal]
    constructor
    · rintro ⟨h₁, h₂, _⟩; constructor
      · have v := (le_div_iff₀ hb).mpr (by linarith only [h₂] : (1 - y.weights 0) * b ≤ V)
        linarith
      · apply (le_div_iff₀ ha).mpr; linarith
    · rintro ⟨h₁, h₂⟩; refine ⟨?_, ?_, le_max_right _ _⟩
      · have z := (le_div_iff₀ ha).mp h₂; linarith
      · have z := (le_div_iff₀ hb).mp (show 1 - y.weights 0 ≤ V / b by linarith); linarith

/-- **A unique pure maximin and a whole interval of mixed minimax strategies.** In the zero-sum
game with rows $(3,0),(0,3),(2,2)$, the row player uniquely optimizes by choosing the last row.
The value is two, and a column lottery is optimal precisely when its probability of the first
column lies between $1/3$ and $2/3$, including both endpoints. No pure column is optimal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.5, p. 50, gives this matrix and asks for all
optimizers; Exercise 2.8, p. 51, asks for an example with a unique pure optimum on one side
and only mixed optima on the other. The value, exact interval and uniqueness are proved here. -/
theorem three_prize_solution (x : StdSimplex ℝ (Fin 3)) (y : StdSimplex ℝ (Fin 2)) :
    matrixGameValue (game 3 3 2) = 2 ∧ (IsMaximinStrategy (game 3 3 2) x ↔ x = .single 2) ∧
      (IsMinimaxStrategy (game 3 3 2) y ↔ 1 / 3 ≤ y.weights 0 ∧ y.weights 0 ≤ 2 / 3) := by
  have H := optimal_lotteries 3 3 2 (by norm_num) (by norm_num) x y
  norm_num at H
  have total := x.total_of_fintype; simp only [Fin.sum_univ_three] at total
  refine ⟨H.1, H.2.1.trans ?_, H.2.2.trans ?_⟩
  · constructor
    · rintro ⟨h0, h1⟩; apply StdSimplex.ext; ext i
      fin_cases i <;> simp [StdSimplex.single] <;> linarith
    · rintro rfl; norm_num [StdSimplex.single]
  · constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith

end MathlibExt.GameTheory.SafeRow
