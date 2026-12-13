/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Divergent strict best replies from sincere Borda ballots -/

@[expose] public section
namespace MathlibExt.GameTheory.SincereBordaCycle

/-- **Winner under three-candidate Borda scoring with fixed tie priority.** A ballot
code from zero to five lists the rankings $012,021,102,120,201,210$ in that order.
Within each ranking zero position points means first place and two means last. Add
these position numbers over all four ballots; the smallest sum wins, breaking ties
by the smallest candidate index. This is equivalent to awarding two, one and zero
Borda points and maximizing the total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, defines equilibrium
for pure actions. The strategic ballot game and tie order are defined here. -/
def winner (f : Fin 4 → Fin 6) : Fin 3 :=
  let r : Fin 6 → Fin 3 → ℕ :=
    ![![0, 1, 2],![0, 2, 1],![1, 0, 2],![2, 0, 1],![1, 2, 0],![2, 1, 0]]
  let sum := fun j => r (f 0) j + r (f 1) j + r (f 2) j + r (f 3) j
  if sum 0 ≤ sum 1 ∧ sum 0 ≤ sum 2 then 0 else if sum 1 ≤ sum 2 then 1 else 2

/-- **Even the same first strict best reply can lead to repetition or convergence.**
True rankings are $021,120,201,102$ for voters zero through three. Start with everyone
reporting sincerely. A move changes only one ballot, strictly improves the winner in
that voter's true order, and attains a winner at least as good as with any of its six
reports. There is a four-move cycle back to sincerity. After the same first move there
is also a path to a pure equilibrium, where no voter has a profitable ballot change.
The cycle visits all three winners. Repeating it forever does not require counting any
unchanged or payoff-neutral moves as improvements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The cycle and terminating best replies from the same first move are proved here. -/
theorem paths :
    let T : Fin 4 → Fin 6 := ![1, 3, 4, 2]
    let r : Fin 6 → Fin 3 → ℕ :=
    ![![0, 1, 2],![0, 2, 1],![1, 0, 2],![2, 0, 1],![1, 2, 0],![2, 1, 0]]
    let step := fun f g : Fin 4 → Fin 6 => ∃ i : Fin 4,
      (∀ j, j≠i → f j=g j) ∧ r (T i) (winner g) < r (T i) (winner f) ∧
      ∀ b : Fin 6, r (T i) (winner g) ≤ r (T i) (winner (Function.update f i b))
    let rest := fun f : Fin 4 → Fin 6 => ∀ i b,
      r (T i) (winner f) ≤ r (T i) (winner (Function.update f i b))
    ∃ a b c d e f g h : Fin 4 → Fin 6,
      step T a ∧ step a b ∧ step b c ∧ step c T ∧
      winner T=0 ∧ winner a=2 ∧ winner b=0 ∧ winner c=1 ∧
      step a d ∧ step d e ∧ step e f ∧ step f g ∧ step g h ∧ rest h := by
  intro T r step rest
  refine ⟨![1, 5, 4, 2],![0, 5, 4, 2],![0, 3, 4, 2],![1, 5, 4, 0],![1, 5, 5, 0],
    ![0, 5, 5, 0],![0, 5, 5, 2],![0, 5, 1, 2], ?_⟩
  dsimp only [step, rest, T, r]; decide +kernel

end MathlibExt.GameTheory.SincereBordaCycle
