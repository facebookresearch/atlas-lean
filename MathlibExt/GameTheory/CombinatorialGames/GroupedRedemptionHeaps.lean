/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Grouped quotes for a shared heap exchange -/

@[expose] public section
namespace MathlibExt.GameTheory.GroupedRedemptionHeaps

/-- **Losing indicator while one shared exchange remains.** Ordinary moves remove
one or two counters. Instead, on a nonempty heap a player may spend the exchange
and hand the opponent an ordinary heap of size $R(\lfloor n/3\rfloor)$. On that
ordinary heap exactly multiples of three lose; this ordinary outcome rule is an
input. Normal play ends at zero even if the exchange is unused. A quote may exceed
the original size because the exchange can never be used a second time.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4, p. 14, distinguishes
winning and losing positions. The grouped exchange table is specified here. -/
def loses (R : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | 1 => false
  | n + 2 => !(loses R (n + 1) || loses R n || decide (R ((n + 2) / 3) % 3=0))

/-- **Only one position per price block can reveal a redemption quote.** With a
single shared exchange, any heap one or two above a multiple of three still wins.
At a positive multiple $3j$ the heap loses precisely when quote $R(j)$ is not a
multiple of three. Thus two arbitrary tables give identical outcomes at every
heap exactly when they agree on divisibility by three in every positive block;
no outcome reveals anything about their quotes in block zero. In particular any
chosen set of positive blocks can be made exactly the set of losing block starts,
with quotes bounded by one, without changing any other positive-heap outcomes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4, p. 14, provides the
normal-play outcome criterion. The observable part of the exchange schedule is derived here. -/
theorem observable :
    (∀ R j, (loses R (3 * j)=true ↔ j=0 ∨ R j % 3≠0) ∧
      loses R (3 * j + 1)=false ∧ loses R (3 * j + 2)=false) ∧
    (∀ R S, (∀ n, loses R n=loses S n) ↔ ∀ j>0, (R j % 3=0 ↔ S j % 3=0)) ∧
    ∀ P : ℕ → Prop,∃ R : ℕ → ℕ, (∀ j, R j≤1) ∧ ∀ j>0, (loses R (3 * j)=true ↔ P j) := by
  classical
  have step R n : loses R (n + 2)=
      !(loses R (n + 1) || loses R n || decide (R ((n + 2) / 3) % 3=0)) := rfl
  have block R j : (loses R (3 * j)=true ↔ j=0 ∨ R j % 3≠0) ∧
      loses R (3 * j + 1)=false ∧ loses R (3 * j + 2)=false := by
    induction j with
    | zero => simp [loses]
    | succ j ih =>
      have idx : 3 * (j + 1)=3 * j + 1 + 2 := by omega
      have root : loses R (3 * (j + 1))= !decide (R (j + 1) % 3=0) := by
        rw [idx, step, show 3 * j + 1 + 1=3 * j + 2 by omega, ih.2.2, ih.2.1,
          show (3 * j + 1 + 2) / 3=j + 1 by omega]; rfl
      have one : loses R (3 * (j + 1) + 1)=false := by
        rw [show 3 * (j + 1) + 1=3 * j + 2 + 2 by omega, step,
          show 3 * j + 2 + 1=3 * (j + 1) by omega, root,
          ih.2.2, show (3 * j + 2 + 2) / 3=j + 1 by omega]; cases decide (R (j + 1) % 3=0) <;> rfl
      refine ⟨?_, one, ?_⟩
      · rw [root]; simp
      · rw [step, one, root, show (3 * (j + 1) + 2) / 3=j + 1 by omega]
        cases decide (R (j + 1) % 3=0) <;> rfl
  refine ⟨block, ?_, ?_⟩
  · intro R S; constructor
    · intro all j pos; have l := (block R j).1; have r := (block S j).1
      rw [all] at l
      have nz := pos.ne'; tauto
    · intro h n; let j := n / 3
      have which : n=3 * j ∨ n=3 * j + 1 ∨ n=3 * j + 2 := by dsimp [j]; omega
      rcases which with z|z|z
      · rw [z]; by_cases zero : j=0
        · rw [zero]; rfl
        · have same := h j (Nat.pos_of_ne_zero zero)
          have l := (block R j).1; have r := (block S j).1
          cases a : loses R (3 * j) <;> cases b : loses S (3 * j) <;> simp_all
      · rw [z, (block R j).2.1, (block S j).2.1]
      · rw [z, (block R j).2.2, (block S j).2.2]
  · intro P; let R := fun j => if P j then 1 else 0
    refine ⟨R, fun j => by dsimp [R]; split <;> decide, ?_⟩
    intro j pos; rw [(block R j).1]; dsimp [R]; split <;> simp_all [pos.ne']

end MathlibExt.GameTheory.GroupedRedemptionHeaps
