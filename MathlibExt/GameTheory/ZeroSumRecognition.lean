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

/-! # Recognition of strategically zero-sum bimatrix games -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ZeroSumRecognition

open Finset

/-- **Anchored interaction of a payoff table.** Given reference actions $r,c$, subtract the
payoffs at $(i,c)$ and $(r,j)$ from the payoff at $(i,j)$ and add back the reference payoff.
Terms depending on only one of the two actions have zero interaction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, compares unilateral
payoffs in a bimatrix game. This interaction convention is defined here. -/
def cross {I J : Type*} (A : I → J → ℝ) (r : I) (c : J) (i : I) (j : J) :=
  A i j - A i c - A r j + A r c

/-- **Recognition by anchored differences.** Fix a row and a column in a real bimatrix
game with payoffs $A,B$. For a positive relative scale $s$, the game has representations
$A_{ij}=Z_{ij}+v_j$, $sB_{ij}=-Z_{ij}+u_i$ exactly when every anchored interaction of $A$
plus $s$ times the corresponding interaction of $B$ vanishes. If any interaction of $B$
is nonzero, at most one relative scale works. If all interactions of both tables vanish,
every positive relative scale works. No finiteness is needed for this pointwise statement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, gives the bimatrix
best-response inequalities. The recognition and scale test are proved here. -/
theorem recognize {I J : Type*} (A B : I → J → ℝ) (r : I) (c : J) :
    let rep := fun s : ℝ => ∃ Z : I → J → ℝ, ∃ v : J → ℝ, ∃ u : I → ℝ,
      ∀ i j, A i j = Z i j + v j ∧ s * B i j = -Z i j + u i
    (∀ s, rep s ↔ ∀ i j, cross A r c i j + s * cross B r c i j=0) ∧
      ∀ i j, cross B r c i j ≠ 0 → ∀ s, rep s → s= -cross A r c i j / cross B r c i j := by
  intro rep
  have test (s : ℝ) : rep s ↔ ∀ i j, cross A r c i j + s * cross B r c i j=0 := by
    constructor
    · rintro ⟨Z, v, u, h⟩ i j; dsimp [cross]
      linarith [(h i j).1, (h i j).2, (h i c).1, (h i c).2,
        (h r j).1, (h r j).2, (h r c).1, (h r c).2]
    · intro h; let v := fun j => A r j + s * B r j
      refine ⟨fun i j => A i j - v j, v, fun i => A i c + s * B i c - v c, ?_⟩
      intro i j; have e := h i j; dsimp [cross] at e; dsimp [v]; constructor <;> linarith
  refine ⟨test, ?_⟩; intro i j ne s h; apply (eq_div_iff ne).2; linarith [(test s).1 h i j]

/-- **Mixed equilibrium is a saddle after recognition.** On finite action sets let the two
real payoff tables be a zero-sum table and its negative, with an opponent-dependent shift
in each and a strictly positive rescaling of the second. For any pair of unit-mass strategies,
neither player gains by a unilateral switch to another probability distribution exactly when
the original row strategy maximizes and the column strategy minimizes the expected zero-sum
payoff against the other. Weak inequalities preserve indifference. The focal profile is an
equilibrium when its own strategies are nonnegative as well.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, gives the two mixed
unilateral comparisons. Their saddle equivalence for this representation is proved here. -/
theorem saddle {I J : Type*} [Fintype I] [Fintype J] (A B Z : I → J → ℝ) (v : J → ℝ) (u : I → ℝ)
    (s : ℝ) (hs : 0 < s) (rep : ∀ i j, A i j = Z i j + v j ∧ s * B i j = -Z i j + u i)
    (x : I → ℝ) (y : J → ℝ) (mx : (∑ i, x i) = 1) (my : (∑ j, y j) = 1) :
    let E := fun (F : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) => ∑ i, p i*∑ j, q j * F i j
    ((∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → E A p y ≤ E A x y) ∧
      (∀ q : J → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 → E B x q ≤ E B x y)) ↔
      ((∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → E Z p y ≤ E Z x y) ∧
      (∀ q : J → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 → E Z x y ≤ E Z x q)) := by
  intro E
  have row (p : I → ℝ) (mass : (∑ i, p i) = 1) : E A p y=E Z p y+∑ j, y j * v j := by
    dsimp [E]; simp_rw [fun i j => (rep i j).1, mul_add, sum_add_distrib]
    have k := sum_mul (s := univ) p (∑ j, y j * v j)
    rw [mass, one_mul] at k; simp_rw [mul_add, sum_add_distrib]; rw [← k]
  have col (q : J → ℝ) (mass : (∑ j, q j) = 1) : s * E B x q= -E Z x q+∑ i, x i * u i := by
    dsimp [E]; rw [mul_sum,← sum_neg_distrib,← sum_add_distrib]; apply sum_congr rfl; intro i _
    have e (j) : s * (q j * B i j) = -(q j * Z i j) + q j * u i := by
      linarith [congrArg (q j * ·) (rep i j).2]
    rw [mul_left_comm, mul_sum]; simp_rw [e]
    rw [sum_add_distrib, sum_neg_distrib,← sum_mul, mass]; ring
  apply and_congr
  · exact forall_congr' fun p => forall_congr' fun _ => forall_congr' fun m => by
      rw [row p m, row x mx]; simp
  · exact forall_congr' fun q => forall_congr' fun _ => forall_congr' fun m => by
      rw [← mul_le_mul_iff_right₀ hs, col q m, col y my]; constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.ZeroSumRecognition
