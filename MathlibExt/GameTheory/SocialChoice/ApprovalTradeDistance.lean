/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Distance between approval profiles with unchanged totals -/

@[expose] public section
namespace MathlibExt.GameTheory.ApprovalTradeDistance
open Finset

/-- **Transfer between complementary pair types.** Four candidates A, B, C, D appear on
two-mark approval ballots. The three types of complementary pairs are (AB,CD), (AC,BD)
and (AD,BC). Store the first ballot counts in a vector $x$ and the second in $y$. Moving
one unit from component $i$ to a different component $j$ of each vector replaces two
ballots without changing any candidate's total approval score. The operation is legal
only when both source counts are positive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 223–224, describes approval voting.
The complementary-pair transfer operation is defined here. -/
def shift (x : Fin 3 → ℕ) (i j k : Fin 3) := if k=i then x k - 1 else if k=j then x k + 1 else x k

/-- **Reconfiguration by actual ballot trades.** A length-zero sequence leaves both
frequency vectors unchanged. Each further move may consume one present complementary
ballot pair and create one pair of a different type. Ballots with the same marks are
indistinguishable. A trade counts as one move, not two voter edits.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 223–224, uses totals of approval
marks. This score-preserving trade distance model is defined here. -/
inductive Trades : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℕ → (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop
  | nil (x y) : Trades x y 0 x y
  | step {x y X Y k} (i j : Fin 3) (diff : i ≠ j) (first : 0 < x i) (other : 0 < y i)
      (rest : Trades (shift x i j) (shift y i j) k X Y) : Trades x y (k + 1) X Y

private def dist (x X : Fin 3 → ℕ) := ∑ k, (x k - X k)

private theorem down (x X : Fin 3 → ℕ) (i j : Fin 3) (diff : i ≠ j) :
    dist x X ≤ dist (shift x i j) X + 1 ∧
      (X i < x i → x j < X j → dist x X=dist (shift x i j) X + 1) := by
  fin_cases i <;> fin_cases j <;> simp_all [dist, shift, Fin.sum_univ_three] <;> omega

/-- **Shortest score-preserving trade sequence.** Suppose the initial and target ballot
frequencies give each of the four candidates the same score in both elections. Using the
pair order (AB,CD), (AC,BD), (AD,BC), write $x_i$ and $X_i$ for the initial and target
counts of the first member of each pair. Then the least possible number of complementary
pair trades is $\sum_i\max(0,x_i-X_i)$. The formula needs no independently supplied
voter count. It permits repeated ballot types and zero scores, and the minimum is attained
by a sequence using only ballot types present when each move is made.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 223–224, describes total approvals.
The reconfiguration distance between fixed-score profiles is proved here. -/
theorem distance (x y X Y : Fin 3 → ℕ)
    (a : x 0 + x 1 + x 2 = X 0 + X 1 + X 2) (b : x 0 + y 1 + y 2 = X 0 + Y 1 + Y 2)
    (c : x 1 + y 0 + y 2 = X 1 + Y 0 + Y 2) (d : x 2 + y 0 + y 1 = X 2 + Y 0 + Y 1) :
    IsLeast {k | Trades x y k X Y} (∑ k, (x k - X k)) := by
  have build (m : ℕ) : ∀ u v : Fin 3 → ℕ,
      (∑ k, u k)=(∑ k, X k) → (∀ k, u k + Y k=X k + v k) → dist u X=m → Trades u v m X Y := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u v mass gap len
      by_cases eq : u=X
      · subst u; have ev : v=Y := funext fun k => by have := gap k; omega
        subst v; have z : m=0 := by simpa [dist] using len.symm
        rw [z]; exact .nil _ _
      · have gt : ∃ i, X i < u i := by
          by_contra! no; apply eq; funext k
          exact (sum_eq_sum_iff_of_le (fun i _ => no i)).1 mass k (mem_univ _)
        have lt : ∃ j, u j < X j := by
          by_contra! no; apply eq; funext k
          exact ((sum_eq_sum_iff_of_le (fun j _ => no j)).1 mass.symm k (mem_univ _)).symm
        obtain ⟨i, hi⟩ := gt; obtain ⟨j, hj⟩ := lt
        have ne : i ≠ j := by rintro rfl; omega
        have red := (down u X i j ne).2 hi hj
        have nv : 0 < v i := by have := gap i; omega
        have newmass : (∑ k, shift u i j k)=(∑ k, X k) := by
          rw [← mass]
          fin_cases i <;> fin_cases j <;> simp_all [shift, Fin.sum_univ_three] <;> omega
        have newgap k : shift u i j k + Y k=X k + shift v i j k := by
          have old := gap k; dsimp [shift]; split_ifs <;> grind
        have h := ih _ (by omega : dist (shift u i j) X < m) _ _ newmass newgap rfl
        rw [← len, red]; exact .step i j ne (by omega) nv h
  constructor
  · apply build _ x y _ _ rfl
    · simpa only [Fin.sum_univ_three] using a
    · intro i; fin_cases i <;> dsimp <;> omega
  · rintro k (h : Trades x y k X Y); change dist x X ≤ k
    clear a b c d build
    induction h with
    | nil => simp [dist]
    | @step x y X Y k i j ne px py rest ih => have bound := (down x X i j ne).1; omega

end MathlibExt.GameTheory.ApprovalTradeDistance
