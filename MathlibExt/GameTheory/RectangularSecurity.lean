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
# Security strategies and inactive actions in rectangular matrix games

Exact pure-deviation inequalities certify a game value without running a numerical solver.
A zero-probability row or column can still matter: changing its payoff enough to close its
security gap may create a profitable deviation, even though it is never used by the certificate.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.RectangularSecurity

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumLP MathlibExt.GameTheory.ZeroSumOptimal

/-- **Two rectangular zero-sum games.** The row player maximizes the indicated payoff and the
column player minimizes it. The false index selects the first of two three-by-four tables,
the true index the second; both players may use arbitrary lotteries on their respective actions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercises 2.3 and 2.4, p. 50, give the respective numerical
matrices. Their zero-based indices and Boolean table selector are the encoding used here. -/
def table (second : Bool) : Matrix (Fin 3) (Fin 4) ℝ :=
  if second then !![0, 9, 1, 1; 5, 0, 6, 7; 2, 4, 3, 3]
  else !![8, 3, 4, 1; 4, 7, 1, 6; 0, 3, 8, 5]

private def rwts (second : Bool) : Fin 3 → ℝ :=
  if second then ![5 / 14, 9 / 14, 0] else ![31 / 96, 3 / 8, 29 / 96]

private def cwts (second : Bool) : Fin 4 → ℝ :=
  if second then ![9 / 14, 5 / 14, 0, 0] else ![1 / 3, 0, 1 / 4, 5 / 12]

private def val (second : Bool) : ℝ := if second then 45 / 14 else 49 / 12

private def rowLaw (b : Bool) : StdSimplex ℝ (Fin 3) := StdSimplex.ofWeights (rwts b)
  (by intro i; cases b <;> fin_cases i <;> norm_num [rwts])
  (by cases b <;> norm_num [rwts, Fin.sum_univ_three])

private def colLaw (b : Bool) : StdSimplex ℝ (Fin 4) := StdSimplex.ofWeights (cwts b)
  (by intro j; cases b <;> fin_cases j <;> norm_num [cwts])
  (by cases b <;> norm_num [cwts, Fin.sum_univ_four])

private theorem cert (b : Bool) : matrixGameValue (table b) = val b ∧
    IsMaximinStrategy (table b) (rowLaw b) ∧ IsMinimaxStrategy (table b) (colLaw b) := by
  apply matrixGameValue_eq_of_certificate
  · intro j; cases b <;> fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_three,
      rowLaw, rwts, val, table]
  · intro i; cases b <;> fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four,
      colLaw, cwts, val, table]

private theorem row_iff (b : Bool) (x : StdSimplex ℝ (Fin 3)) :
    IsMaximinStrategy (table b) x ↔ ∀ i, x.weights i = rwts b i := by
  constructor
  · intro hx
    have h := (isMaximinStrategy_iff (by decide) (by decide) _ _).mp hx
    rw [(cert b).1] at h
    have a := h 0; have c := h 1; have d := h 2; have e := h 3
    have total := x.total_of_fintype; simp only [Fin.sum_univ_three] at total
    have pos := x.weights_nonneg 2
    intro i; cases b <;> fin_cases i <;>
      norm_num [table, val, rwts, vecMul, dotProduct, Fin.sum_univ_three] at a c d e ⊢ <;> linarith
  · intro hx; have eq : x = rowLaw b := by
      apply StdSimplex.ext; ext i; simpa [rowLaw] using hx i
    exact eq ▸ (cert b).2.1

private theorem col_iff (b : Bool) (y : StdSimplex ℝ (Fin 4)) :
    IsMinimaxStrategy (table b) y ↔ ∀ j, y.weights j = cwts b j := by
  constructor
  · intro hy
    have h := (isMinimaxStrategy_iff (by decide) (by decide) _ _).mp hy
    rw [(cert b).1] at h
    have a := h 0; have c := h 1; have d := h 2
    have total := y.total_of_fintype; simp only [Fin.sum_univ_four] at total
    have p₁ := y.weights_nonneg 1; have p₂ := y.weights_nonneg 2; have p₃ := y.weights_nonneg 3
    intro j; cases b <;> fin_cases j <;>
      norm_num [table, val, cwts, mulVec, dotProduct, Fin.sum_univ_four] at a c d ⊢ <;> linarith
  · intro hy; have eq : y = colLaw b := by
      apply StdSimplex.ext; ext j; simpa [colLaw] using hy j
    exact eq ▸ (cert b).2.2

/-- **Values and unique optimal lotteries in two three-by-four games.** In the first zero-sum
matrix the value is $49/12$, with row probabilities $(31/96,3/8,29/96)$ and column probabilities
$(1/3,0,1/4,5/12)$. In the second the value is $45/14$, with row $(5/14,9/14,0)$ and column
$(9/14,5/14,0,0)$. In each game these are the only lotteries achieving their respective
security bounds against every opposing lottery.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercises 2.3–2.4, p. 50, ask for the values and some
optimal strategies for their numerical tables. The exact solutions, including uniqueness for
both players in both games, are proved here. -/
theorem optimal_profiles (b : Bool) (x : StdSimplex ℝ (Fin 3)) (y : StdSimplex ℝ (Fin 4)) :
    matrixGameValue (table b) = (if b then 45 / 14 else 49 / 12) ∧
      (IsMaximinStrategy (table b) x ↔ ∀ i, x.weights i =
        (if b then ![5 / 14, 9 / 14, 0] else ![31 / 96, 3 / 8, 29 / 96]) i) ∧
      (IsMinimaxStrategy (table b) y ↔ ∀ j, y.weights j =
        (if b then ![9 / 14, 5 / 14, 0, 0] else ![1 / 3, 0, 1 / 4, 5 / 12]) j) :=
  ⟨(cert b).1, row_iff b x, col_iff b y⟩

/-- **Sensitivity of the unused actions in the second game.** Increase the third row by $r$,
the third column by $s$, and the fourth column by $t$, adding both offsets at an intersection.
The shifts may have either sign. For row weights $(5/14,9/14,0)$ and column weights
$(9/14,5/14,0,0)$, the two lotteries still certify value $45/14$ exactly
when $r\le1/2$, $s\ge-1$, and $t\ge-23/14$. Equality is allowed: a previously unused
alternative can tie the value without invalidating the certificate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.4, p. 50, specifies only the unperturbed table
and asks for a value and optimal play. The three simultaneous payoff shifts, their sharp
thresholds and included boundary cases are proved here. -/
theorem offset_certificate (r s t : ℝ) (x : StdSimplex ℝ (Fin 3)) (y : StdSimplex ℝ (Fin 4))
    (hx : ∀ i, x.weights i = ![(5 / 14 : ℝ), 9 / 14, 0] i)
    (hy : ∀ j, y.weights j = ![(9 / 14 : ℝ), 5 / 14, 0, 0] j) :
    let B := Matrix.of fun (i : Fin 3) (j : Fin 4) => table true i j +
      (if i = 2 then r else 0) + (if j = 2 then s else if j = 3 then t else 0)
    (matrixGameValue B = 45 / 14 ∧ IsMaximinStrategy B x ∧ IsMinimaxStrategy B y) ↔
      r ≤ 1 / 2 ∧ -1 ≤ s ∧ -(23 / 14) ≤ t := by
  intro B
  have left : (∀ j, (45 / 14 : ℝ) ≤ (x.weights ᵥ* B) j) ↔ -1 ≤ s ∧ -(23 / 14) ≤ t := by
    constructor <;> intro h <;>
      simp [Fin.forall_fin_succ, B, table, vecMul, dotProduct, Fin.sum_univ_three, hx] at * <;>
      grind
  have right : (∀ i, (B *ᵥ y.weights) i ≤ (45 / 14 : ℝ)) ↔ r ≤ 1 / 2 := by
    simp [Fin.forall_fin_succ, B, table, mulVec, dotProduct, Fin.sum_univ_four, hy]
    grind
  constructor
  · rintro ⟨v, row, col⟩
    have a := (isMaximinStrategy_iff (by decide) (by decide) B x).mp row
    have b := (isMinimaxStrategy_iff (by decide) (by decide) B y).mp col
    rw [v] at a b; exact ⟨right.mp b, left.mp a⟩
  · rintro ⟨a, b⟩; exact matrixGameValue_eq_of_certificate x y (left.mpr b) (right.mpr a)

end MathlibExt.GameTheory.RectangularSecurity
