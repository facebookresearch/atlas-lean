/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # The parity obstruction for a weighted classical Bell game -/

@[expose] public section
namespace BellDefect

/-- **A four-cell parity request has a defect if its entries have odd parity.**
The row and column questions are bits. Local answers must combine by exclusive or.
Each answer appears twice across the square, whereas the requests need not have even parity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.1.2, Theorem 20.2, p. 404, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This extends the parity obstruction from the AND request to arbitrary requests. -/
def defect (t : Bool → Bool → Bool) :=
  (t false false ^^ t false true) ^^ (t true false ^^ t true true)

/-- **Cost of the question pairs on which a deterministic strategy loses.**
The weight table need not be uniform. Row and column answers depend only on their own question.
For normalized weights this sum is the failure probability of the strategy.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.1.2, Theorem 20.2, p. 404, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This uses weighted inputs for the classical game. -/
def loss (w : Bool → Bool → ℚ) (t : Bool → Bool → Bool) (a b : Bool → Bool) : ℚ :=
  ∑ x, ∑ y, if (a x ^^ b y) = t x y then 0 else w x y

private theorem rect (t : Bool → Bool → Bool) :
    (∃ a b : Bool → Bool, ∀ x y, (a x ^^ b y) = t x y) ↔ defect t = false := by decide +revert

/-- **Odd parity costs precisely the weight of a lightest question.**
Let the weights be nonnegative, let $(i,j)$ be a cell of least weight, and let $c$ be
$w(i,j)$ when `defect t` holds and $0$ otherwise. Some deterministic strategy has loss exactly
$c$, and for every finite family of deterministic strategies with nonnegative rational
probabilities summing to one, the expected loss is at least $c$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.1.2, Theorem 20.2, p. 404, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source proves the uniform AND case. The weighted optimum and attainment for any parity
request are proved here. -/
theorem optimum (w : Bool → Bool → ℚ) (t : Bool → Bool → Bool) (i j : Bool)
    (nn : ∀ x y, 0 ≤ w x y) (least : ∀ x y, w i j ≤ w x y) :
    let c := if defect t then w i j else 0
    (∃ a b, loss w t a b = c) ∧
    ∀ {S : Type} [Fintype S] (p : S → ℚ) (a b : S → Bool → Bool),
      (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 → c ≤ ∑ s, p s * loss w t (a s) (b s) := by
  intro c
  have fixable : ∀ (u : Bool → Bool → Bool) (k l : Bool),
      ∃ a b : Bool → Bool, ∀ x y, ((a x ^^ b y) != u x y) =
        (defect u && (x == k) && (y == l)) := by decide
  obtain ⟨a,b,ok⟩ := fixable t i j
  constructor
  · refine ⟨a,b,?_⟩; unfold loss; dsimp [c]
    have cell (x y : Bool) : (if (a x ^^ b y) = t x y then 0 else w x y) =
        if defect t && (x == i) && (y == j) then w x y else 0 := by
      rw [←ok x y]; generalize (a x ^^ b y) = u; generalize t x y = v
      cases u <;> cases v <;> rfl
    simp only [cell]; cases i <;> cases j <;> cases defect t <;> simp
  · intro S _ p A B hp total
    have lb (a b : Bool → Bool) : c ≤ loss w t a b := by
      cases h : defect t with
      | false =>
        simp only [c,h,Bool.false_eq_true,↓reduceIte,loss]
        exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split <;> simp [nn]
      | true =>
        have bad : ∃ x y, (a x ^^ b y) ≠ t x y := by
          by_contra! no; have := (rect t).1 ⟨a,b,no⟩; simp_all
        obtain ⟨x,y,e⟩ := bad
        have single (u v : Bool) : 0 ≤ (if (a u ^^ b v) = t u v then 0 else w u v) := by
          split <;> simp [nn]
        have inner := Finset.single_le_sum (f := fun v => if (a x ^^ b v) = t x v then 0 else w x v)
          (fun v _ => single x v) (Finset.mem_univ y)
        have outer := Finset.single_le_sum (fun u (_ : u ∈ Finset.univ) =>
          Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) => single u v)) (Finset.mem_univ x)
        simp only [ite_eq_right e] at inner
        simpa [c,h,loss] using (least x y).trans (inner.trans outer)
    calc c = ∑ s, p s*c := by rw [←Finset.sum_mul,total,one_mul]
         _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (lb _ _) (hp s)

end BellDefect
