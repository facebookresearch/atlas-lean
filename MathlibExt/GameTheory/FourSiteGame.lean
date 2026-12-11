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
# A four-site zero-sum game with partial payoff on adjacent sites

Reflection interchanges the endpoints and the two interior sites. Averaging within each pair
reduces the payoff against an arbitrary opposing lottery to a two-action payoff; the entries
of that smaller matrix are averages, not individual entries of the original matrix.
-/

@[expose] public noncomputable section

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP

namespace MathlibExt.GameTheory.FourSiteGame

/-- **Four ordered sites with adjacency payoff.** Both players choose one of four positions on
a line. Row receives one on a match, $w$ when the sites are consecutive, and zero otherwise;
column minimizes the same amount. The matrix is defined for any real $w$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.16, pp. 52–53, gives the payoff rule at $w=1/2$
and asks for its matrix. The variable adjacency payoff and numerical indexing are defined here. -/
def board (w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, w, 0, 0; w, 1, w, 0; 0, w, 1, w; 0, 0, w, 1]

private abbrev Law (n : ℕ) := StdSimplex ℝ (Fin n)

/-- **Two-action reduction by outer and inner sites.** For the four-site game with real
adjacency payoff $w$, choose an outer or inner site class using any two-action lottery and
then choose uniformly within it. Against any opposing lottery, aggregate its weights on each
class. The resulting payoff uses the two-by-two matrix with rows $(1/2,w/2)$ and
$(w/2,(1+w)/2)$. The identity holds whether it is the row or column player who mixes uniformly
within the classes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.16(b), p. 53, asks whether the game at $w=1/2$
reduces to two actions. These payoff identities against arbitrary opponents and the reduced
matrix for any real adjacency payoff are proved here. -/
theorem class_payoffs (w : ℝ) (p : StdSimplex ℝ (Fin 2)) (q : StdSimplex ℝ (Fin 4)) :
    let z := ![p.weights 0 / 2, p.weights 1 / 2, p.weights 1 / 2, p.weights 0 / 2]
    let y := ![q.weights 0 + q.weights 3, q.weights 1 + q.weights 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, w / 2; w / 2, (1 + w) / 2]
    z ⬝ᵥ (board w *ᵥ q.weights) = p.weights ⬝ᵥ (B *ᵥ y) ∧
      q.weights ⬝ᵥ (board w *ᵥ z) = y ⬝ᵥ (B *ᵥ p.weights) := by
  constructor <;> simp [board, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

private def outer (w : ℝ) := 1 / (2 * (2 - w))
private def inner (w : ℝ) := (1 - w) / (2 * (2 - w))
private def value (w : ℝ) := (1 + w - w ^ 2) / (2 * (2 - w))
private def ws (w : ℝ) := ![outer w, inner w, inner w, outer w]

private def equalizer (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) : Law 4 :=
  StdSimplex.ofWeights (ws w) (by
    have h : 0 < 2 - w := by linarith [hw.2]
    have a : 0 ≤ outer w := by unfold outer; positivity
    have b : 0 ≤ inner w := div_nonneg (sub_nonneg.mpr hw.2) (by positivity)
    intro i; fin_cases i <;> first | exact a | exact b)
    (by have h : 2 - w ≠ 0 := by linarith [hw.2]
        simp [ws, outer, inner, Fin.sum_univ_four]; field_simp; ring)

private theorem equations (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∀ j, ((equalizer w hw).weights ᵥ* board w) j = value w) ∧
    (∀ i, (board w *ᵥ (equalizer w hw).weights) i = value w) := by
  have h : 2 - w ≠ 0 := by linarith [hw.2]
  constructor <;> intro i <;> fin_cases i <;>
    simp [equalizer, ws, outer, inner, value, board, vecMul, mulVec, dotProduct,
      Fin.sum_univ_four] <;>
    field_simp <;> ring

/-- **Equalizing play and value for variable adjacency payoff.** In the four-site zero-sum
game with $0\le w\le1$, the same lottery for either player gives each endpoint weight
$1/(2(2-w))$ and each interior site weight $(1-w)/(2(2-w))$. It earns exactly the value
$(1+w-w^2)/(2(2-w))$ against every pure opposing action. No assertion of uniqueness for all
parameters is needed, and at $w=1$ the interior probabilities vanish.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.16(c), p. 53, asks for a value and optimal
strategies at adjacency payoff one half. The formula over the full interval of parameters,
including both endpoints, is proved here. -/
theorem adjacency_value (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    let V := (1 + w - w ^ 2) / (2 * (2 - w))
    let a := 1 / (2 * (2 - w))
    let b := (1 - w) / (2 * (2 - w))
    matrixGameValue (board w) = V ∧ ∃ p : StdSimplex ℝ (Fin 4),
      (∀ i, p.weights i = ![a, b, b, a] i) ∧
      (∀ j, (p.weights ᵥ* board w) j = V) ∧ (∀ i, (board w *ᵥ p.weights) i = V) ∧
      IsMaximinStrategy (board w) p ∧ IsMinimaxStrategy (board w) p := by
  intro V a b
  have e := equations w hw
  have h := matrixGameValue_eq_of_certificate (A := board w) (equalizer w hw) (equalizer w hw)
    (t := V) (fun j => (e.1 j).ge) (fun i => (e.2 i).le)
  exact ⟨h.1, equalizer w hw, fun i => by simp [equalizer, ws, outer, inner, a, b], e.1, e.2, h.2⟩

/-- **Unique optimal lotteries at half-credit for neighboring sites.** On four positions in
order, with payoff one for the same position, one half for an adjacent position, and zero
otherwise, the value is $5/12$. For either player the only optimal lottery gives weights
$(1/3,1/6,1/6,1/3)$ in order. Optimality is against all opposing lotteries, not only the ones
invariant under reflection.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.16, pp. 52–53, asks for the matrix, reduction,
value and optimal strategies. The exact values and uniqueness among all independent lotteries
are established here. -/
theorem half_credit_solution (x y : StdSimplex ℝ (Fin 4)) :
    matrixGameValue (board (1 / 2)) = 5 / 12 ∧
      (IsMaximinStrategy (board (1 / 2)) x ↔
        ∀ i, x.weights i = ![1 / 3, 1 / 6, 1 / 6, 1 / 3] i) ∧
      (IsMinimaxStrategy (board (1 / 2)) y ↔
        ∀ j, y.weights j = ![1 / 3, 1 / 6, 1 / 6, 1 / 3] j) := by
  have h := adjacency_value (1 / 2) (by constructor <;> norm_num); norm_num at h
  refine ⟨h.1, ?_, ?_⟩
  · rw [isMaximinStrategy_iff (by decide) (by decide), h.1]; constructor
    · intro eq; have total := x.total_of_fintype; simp only [Fin.sum_univ_four] at total
      have a := eq 0; have b := eq 1; have c := eq 2; have d := eq 3
      intro i; fin_cases i <;>
        norm_num [vecMul, dotProduct, Fin.sum_univ_four, board] at a b c d ⊢ <;> linarith
    · intro eq j; fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_four, board, eq]
  · rw [isMinimaxStrategy_iff (by decide) (by decide), h.1]; constructor
    · intro eq; have total := y.total_of_fintype; simp only [Fin.sum_univ_four] at total
      have a := eq 0; have b := eq 1; have c := eq 2; have d := eq 3
      intro i; fin_cases i <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_four, board] at a b c d ⊢ <;> linarith
    · intro eq i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, board, eq]

/-- **Optimal play at full adjacency credit.** At $w=1$ on four ordered sites, a row lottery
is optimal exactly when half its mass is on the left pair of sites. Within each half, row can
split the mass arbitrarily. Column, in contrast, must put one half on each endpoint and no
weight at either interior site. The value is one half.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.16, pp. 52–53, uses half credit on adjacent
sites. This full-credit variant and both complete optimal-strategy descriptions are proved here. -/
theorem full_credit_faces (x y : StdSimplex ℝ (Fin 4)) :
    matrixGameValue (board 1) = 1 / 2 ∧
      (IsMaximinStrategy (board 1) x ↔ x.weights 0 + x.weights 1 = 1 / 2) ∧
      (IsMinimaxStrategy (board 1) y ↔ ∀ i, y.weights i = ![1 / 2, 0, 0, 1 / 2] i) := by
  have val := (adjacency_value 1 (by constructor <;> norm_num)).1; norm_num at val
  have sx := x.total_of_fintype; have sy := y.total_of_fintype
  simp only [Fin.sum_univ_four] at sx sy
  refine ⟨val, ?_, ?_⟩
  · rw [isMaximinStrategy_iff (by decide) (by decide), val]; constructor
    · intro hx; have h₀ := hx 0; have h₃ := hx 3
      norm_num [board, vecMul, dotProduct, Fin.sum_univ_four] at h₀ h₃; linarith
    · intro half j; fin_cases j <;> norm_num [board, vecMul, dotProduct, Fin.sum_univ_four] <;>
        linarith [StdSimplex.weights_nonneg (w := x) 1, StdSimplex.weights_nonneg (w := x) 2]
  · rw [isMinimaxStrategy_iff (by decide) (by decide), val]; constructor
    · intro hy; have h₁ := hy 1; have h₂ := hy 2
      norm_num [board, mulVec, dotProduct, Fin.sum_univ_four] at h₁ h₂
      intro i; fin_cases i <;> norm_num <;>
        linarith [StdSimplex.weights_nonneg (w := y) 1, StdSimplex.weights_nonneg (w := y) 2]
    · intro hy i; fin_cases i <;> norm_num [board, mulVec, dotProduct, Fin.sum_univ_four, hy]

end MathlibExt.GameTheory.FourSiteGame
