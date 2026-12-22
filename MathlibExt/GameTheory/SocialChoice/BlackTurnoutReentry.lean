/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Turnout reversals when majority takes precedence over Borda -/

@[expose] public section
namespace MathlibExt.GameTheory.BlackTurnoutReentry

/-- **Pairwise vote margins at a given turnout of the joining bloc.** There are $m+1$
ballots ranking $A,B,C$ and $m$ ranking $B,C,A$. The $j$ new voters all rank $C,A,B$.
Names are numbered $A=0,B=1,C=2$, and a smaller rank is better. Each ballot contributes
one to a favorable comparison, minus one to an unfavorable one, and zero to self-comparison.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns preference
profiles. The electorate and the joining bloc are defined here. -/
def margin (m j : ℕ) (a b : Fin 3) : ℤ :=
  let cmp := fun (r : Fin 3 → ℕ) => if r a<r b then (1:ℤ) else if r b<r a then -1 else 0
  (m + 1) * cmp ![0, 1, 2]+m * cmp ![2, 0, 1]+j * cmp ![1, 2, 0]

/-- **Identical entrants first elect their last choice, then restore the original winner.**
Use the strict Condorcet winner if one exists. Otherwise admit every candidate with
maximum Borda score, equivalently maximum sum of its pairwise margins. For $m≥5$ the
original winner is $A$. For $1≤j<m-1$ it is $B$, whom every entrant ranks last. At
$j=m-1$ both win, then $A$ wins alone through $m+1$. At $m+2$ both $A$ and $C$ win;
after that $C$ wins alone. Neither switch back to $A$ nor the final rise of $C$ requires
any change in the ordering reported by an entrant. The thresholds below use addition
on naturals so they also specify both boundary ties without subtraction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
from rankings. The majority-first fallback and all turnout regions are analyzed here. -/
theorem regions (m j : ℕ) (large : 5 ≤ m) :
    let M := margin m j
    let beats := fun a => ∀ b, b≠a → 0<M a b
    let points := fun a => M a 0 + M a 1 + M a 2
    let wins := fun a => beats a ∨ (¬(∃ b, beats b)) ∧ ∀ b, points b ≤ points a
    (wins 0 ↔ j=0 ∨ (m≤j + 1 ∧ j≤m + 2)) ∧ (wins 1 ↔ 0<j ∧ j + 1≤m) ∧
      (wins 2 ↔ m + 2≤j) := by
  intro M beats points wins
  have ab : M 0 1=(1:ℤ) + j := by dsimp [M, margin]; norm_num
  have ac : M 0 2=(1:ℤ) - j := by dsimp [M, margin]; norm_num; ring
  have bc : M 1 2=2 * (m:ℤ) + 1 - j := by dsimp [M, margin]; norm_num; ring
  have flip (a b : Fin 3) : M a b= -M b a := by
    fin_cases a <;> fin_cases b <;> norm_num [M, margin] <;> ring
  have self (a : Fin 3) : M a a=0 := by have h := flip a a; omega
  have ba := flip 1 0; have ca := flip 2 0; have cb := flip 2 1
  rw [ab] at ba; rw [ac] at ca; rw [bc] at cb
  simp [wins, beats, points, Fin.forall_fin_succ, Fin.exists_fin_succ, self, ab, ac, bc, ba, ca, cb]
  omega

end MathlibExt.GameTheory.BlackTurnoutReentry
