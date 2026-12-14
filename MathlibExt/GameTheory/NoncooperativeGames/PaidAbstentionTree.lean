/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

/-! # Extremal public forecast books with paid abstention -/

@[expose] public section
namespace MathlibExt.GameTheory.PaidAbstentionTree

/-- **Supported histories and minimax loss of a forecast book.** Each terminal leaf
is one possible history. At a binary fork the forecaster observes the two possible
continuations and either predicts a bit or stands aside. A wrong guess costs two,
a correct guess costs zero and abstention costs one, on either outcome. The other
player chooses the branch after the public action. The pair records leaf count and
least worst total loss; a terminal history requires no more action.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 18.1, p. 312, studies repeated binary
forecasts. The public actions, abstention fee and finite books are defined here. -/
def account : BinaryTree Unit → ℕ × ℕ
  | .nil => (1, 0)
  | .node _ l r =>
    let (a, x) := account l; let (b, y) := account r
    (a + b, min (min (max x (y + 2)) (max (x + 2) y)) (1 + max x y))

/-- **Minimum books that force a loss split into consecutive Fibonacci sizes.**
With one unit charged for abstention and two for a mistaken prediction, the least
number of possible terminal histories forcing loss at least $k$ is $F_{k+2}$,
for every nonnegative integer $k$. For a minimum book forcing $k+2$, the smaller
and larger branches must have $F_{k+2}$ and $F_{k+3}$ histories, respectively,
and these branches themselves force $k$ and $k+1$ in the corresponding order.
Thus allowing the forecaster to buy repeated abstentions changes the size and
structure of the smallest loss-forcing contests, not just the action at one fork.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 18.1, p. 312, supplies the sequential
prediction setting. The leaf threshold and its equality case are derived here. -/
theorem minimum : let F := fun k => Nat.fib (k + 2)
    (∀ k, IsLeast {n | ∃ t, (account t).1=n ∧ k≤(account t).2} (F k)) ∧
      ∀ k l r, let t := BinaryTree.node () l r
        (account t).1=F (k + 2) → k + 2≤(account t).2 →
          ((account l).1=F k ∧ (account r).1=F (k + 1) ∧ k≤(account l).2 ∧ k + 1≤(account r).2) ∨
          ((account r).1=F k ∧ (account l).1=F (k + 1) ∧
            k≤(account r).2 ∧ k + 1≤(account l).2) := by
  intro F
  have addF k : F (k + 2)=F k + F (k + 1) := Nat.fib_add_two
  have start : F 0=1 := rfl; have oneF : F 1=2 := rfl
  have fork (l r : BinaryTree Unit) : account (.node () l r)=
      ((account l).1 + (account r).1, min (min (max (account l).2 ((account r).2 + 2))
      (max ((account l).2 + 2) (account r).2)) (1 + max (account l).2 (account r).2)) := rfl
  have size (t : BinaryTree Unit) : 0<(account t).1 := by
    induction t with
    | nil => decide
    | node u l r hl hr => cases u; rw [fork]; dsimp; omega
  have bound (t : BinaryTree Unit) k (h : k≤(account t).2) : F k≤(account t).1 := by
    induction t generalizing k with
    | nil => change k≤0 at h; have eq : k=0 := by omega
             rw [eq, start]; decide
    | node u l r hl hr =>
      cases u; rw [fork] at h ⊢; dsimp only at h ⊢
      rcases k with _|k
      · rw [start]; have x := size l; have y := size r; omega
      rcases k with _|k
      · rw [oneF]; have x := size l; have y := size r; omega
      rw [addF]
      by_cases big : k + 2≤(account l).2
      · have v := hl (k + 2) big; rw [addF] at v; omega
      by_cases tall : k + 2≤(account r).2
      · have v := hr (k + 2) tall; rw [addF] at v; omega
      by_cases hi : (account l).2≤(account r).2
      · have a := hl k (by omega); have b := hr (k + 1) (by omega); omega
      · have a := hr k (by omega); have b := hl (k + 1) (by omega); omega
  have exactSize k : ∃ t : BinaryTree Unit, account t=(F k, k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _|k
      · exact ⟨.nil, rfl⟩
      rcases k with _|k
      · exact ⟨.node () .nil .nil, rfl⟩
      obtain ⟨l, a⟩ := ih k (by omega); obtain ⟨r, b⟩ := ih (k + 1) (by omega)
      refine ⟨.node () l r, ?_⟩; rw [fork, a, b, addF]; dsimp; congr 1; omega
  refine ⟨?_, ?_⟩
  · intro k; obtain ⟨t, e⟩ := exactSize k
    exact ⟨⟨t, by rw [e], by rw [e]⟩, fun _ ⟨s, eq, atleast⟩ => eq ▸ bound s k atleast⟩
  · intro k l r t total goal; dsimp only [t] at total goal
    rw [fork] at total goal; dsimp only at total goal
    have lb := size l; have rb := size r
    have sl : (account l).2<k + 2 := by by_contra! h; have b := bound l _ h; omega
    have sr : (account r).2<k + 2 := by by_contra! h; have b := bound r _ h; omega
    rw [addF] at total
    by_cases cmp : (account l).2≤(account r).2
    · have a : k≤(account l).2 := by omega
      have b : k + 1≤(account r).2 := by omega
      have p := bound l k a; have q := bound r _ b; left; omega
    · have a : k≤(account r).2 := by omega
      have b : k + 1≤(account l).2 := by omega
      have p := bound r k a; have q := bound l _ b; right; omega

end MathlibExt.GameTheory.PaidAbstentionTree
