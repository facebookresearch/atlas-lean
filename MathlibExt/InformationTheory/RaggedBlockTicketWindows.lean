/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Integer ticket windows for binary conditional splits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan bounds conditional atom masses block by block. The ragged
integer-quota tree and its exact attainable total windows are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RaggedBlockTicketWindows

/-- **Tree of ticket capacities and mandatory positive leaf counts.** A leaf with
parameters $k,c$ must retain between $k+1$ and $c$ integer tickets. Each internal
node is a binary conditional choice; leaves need not be at equal depths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan imposes conditional atom bounds in block sources. The
ragged tree with positive mandatory quotas is defined here. -/
inductive Quotas where
  | leaf (extra cap : ℕ)
  | fork (left right : Quotas)

/-- **Realizability of a total with neither child exceeding twice the other.**
Both child totals must themselves come from legal integer allocations. If a leaf's
mandatory count exceeds its available capacity there is no legal retention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan describes block-by-block conditional concentration
limits. This integer binary-branch retention predicate is defined here. -/
def retains : Quotas → ℕ → Prop
  | .leaf k c,t => k+1≤t ∧ t≤c
  | .fork l r,t => ∃ x y,retains l x ∧ retains r y ∧ x+y=t ∧ x≤2*y ∧ y≤2*x

/-- **Recursive endpoint pair for the total number of retained tickets.** A reversed
pair denotes impossibility. Otherwise combine child floors by a rounded lower bound
and child caps by an upper bound, checking for an impossible child first.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan gives conditional source definitions. The recursive
endpoint calculation for mandatory binary ticket blocks is defined here. -/
def window : Quotas → ℕ × ℕ
  | .leaf k c => (k+1,c)
  | .fork l r =>
    let (a,A) := window l; let (b,B) := window r
    if A<a ∨ B<b then (1,0) else
      (max (a+b) (max ((3*a+1)/2) ((3*b+1)/2)),min (A+B) (min (3*A) (3*B)))

/-- **Every integer between the computed endpoints is attained on any quota tree.**
There are no internal holes, even with unequal mandatory minima and ragged depths.
For a fork and an admissible total, also give a direct split: choose the left count
as the largest of its mandatory minimum, the amount left over after filling the
right child, and the smallest integer at least one third of the total.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan defines block sources by conditional bounds. The no-holes
property and constructive split for this integer retention model are proved here. -/
theorem complete (q : Quotas) : (∀ t,retains q t ↔ (window q).1≤t ∧ t≤(window q).2) ∧
    ∀ l r,q=.fork l r → ∀ t,retains q t →
      let x := max (window l).1 (max (t-(window r).2) ((t+2)/3))
      retains l x ∧ retains r (t-x) ∧ x≤2*(t-x) ∧ t-x≤2*x := by
  have positive (u : Quotas) : 0<(window u).1 := by
    induction u with
    | leaf k c => simp [window]
    | fork l r hl hr => dsimp [window]; split <;> simp_all
  have iffAll (u : Quotas) : ∀ t,retains u t ↔ (window u).1≤t ∧ t≤(window u).2 := by
    induction u with
    | leaf k c => intro t; rfl
    | fork l r L R =>
      intro t; dsimp only [retains,window]; simp_rw [L,R]
      have p := positive l; have q := positive r
      split
      · constructor <;> intro h <;> omega
      · constructor
        · rintro ⟨x,y,h⟩; omega
        · intro h; let x := max (window l).1 (max (t-(window r).2) ((t+2)/3))
          refine ⟨x,t-x,?_⟩; dsimp [x]; omega
  refine ⟨iffAll q,?_⟩; rintro l r rfl t h
  obtain ⟨z,v,L,R,sum,ratio⟩ := h
  rw [iffAll] at L R; dsimp only; rw [iffAll,iffAll]
  have pl := positive l; have pr := positive r; omega

end MathlibExt.InformationTheory.RaggedBlockTicketWindows
