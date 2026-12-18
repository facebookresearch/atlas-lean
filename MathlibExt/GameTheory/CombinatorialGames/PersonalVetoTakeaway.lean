/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Takeaway with personal veto rights -/

@[expose] public section
namespace MathlibExt.GameTheory.PersonalVetoTakeaway

/-- **Winning with distinct stocks of objections.** On a heap of at least two, the
mover proposes removing one or two counters. The rival may accept or spend one of
its own vetoes and force the other quantity. The mover wins only if some proposal
works against both replies. One remaining counter is taken without objection; the
player to face the empty heap loses. Stocks $a,b$ belong to mover and rival, so
they exchange positions when the turn passes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.1, p. 13, uses normal-play
subtraction. The proposals and personal veto stocks are specified here. -/
def wins : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | 1, _, _ => True
  | n + 2, a, b =>
    (¬wins (n + 1) b a ∧ (b=0 ∨ ¬wins n (b - 1) a)) ∨
    (¬wins n b a ∧ (b=0 ∨ ¬wins (n + 1) (b - 1) a))

/-- **With unequal stocks the richer player wins every large heap.** In the game of `wins`,
where `wins n a b` says that the player to move on a heap of $n$ counters, holding $a$ vetoes
against an opponent holding $b$, can force a win, write the heap as $3t+s$ with $0\le s\le 2$.
The player to move wins exactly when $s=0$, $a>b$ and $t>b$; or $s=1$ and ($a\ge b$ or
$t\le a$); or $s=2$, $a\ge b$ and $t\ge b$. If $a>b$, heap $3b$ is losing and every larger
heap is winning. If $a<b$, heap $3a+1$ is winning and every larger heap is losing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.1, p. 13, gives a normal-play
removal game. The personal-budget classification and final exceptional heaps are derived here. -/
theorem outcomes (a b : ℕ) :
    let rule := fun n a b : ℕ => (n % 3=0 ∧ b<a ∧ 3 * b<n) ∨
      (n % 3=1 ∧ (b≤a ∨ n≤3 * a + 1)) ∨ (n % 3=2 ∧ b≤a ∧ 3 * b + 2≤n)
    (∀ n, wins n a b ↔ rule n a b) ∧
      (a>b → ¬wins (3 * b) a b ∧ ∀ n>3 * b, wins n a b) ∧
      (a<b → wins (3 * a + 1) a b ∧ ∀ n>3 * a + 1,¬wins n a b) := by
  intro rule
  have all n x y : wins n x y ↔ rule n x y := by
    induction n using Nat.strong_induction_on generalizing x y with
    | ind n ih =>
      rcases n with _|n
      · simp [wins, rule]
      rcases n with _|n
      · simp [wins, rule]
      rw [wins]; simp only [ih (n + 1) (by omega), ih n (by omega)]
      dsimp only [rule]; have phase : n % 3=0 ∨ n % 3=1 ∨ n % 3=2 := by omega
      rcases phase with h | h|h <;> by_cases e : y=0 <;> by_cases f : x<y <;>
        by_cases g : x=y <;> omega
  refine ⟨fun n => all n a b, ?_, ?_⟩
  · intro lt; constructor
    · rw [all]; dsimp only [rule]; omega
    · intro n hn; rw [all]; dsimp only [rule]; omega
  · intro lt; constructor
    · rw [all]; dsimp only [rule]; omega
    · intro n hn; rw [all]; dsimp only [rule]; omega

end MathlibExt.GameTheory.PersonalVetoTakeaway
