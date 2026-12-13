/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # An arbitrary winner path under entry below every original name -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BottomEntryWinnerPath

/-- **Score tally for the three persistent candidates.** Two voters have order $B,A,C$
and one has $C,A,B$. They all put the $n$ new names below the original three, in a
common order. The same scoring scale $w$ is used at every slate size: a name with $j$
names below it receives $w(j)$ points per ballot. Each new name therefore has score
$3w(j)$ for a distinct $j<n$. The returned triple lists $A,B,C$, in this order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, defines voting
from rankings. The three ballots and their bottom extensions are specified here. -/
def tally (w : ℕ → ℝ) (n : ℕ) : Fin 3 → ℝ :=
  ![3 * w (n + 1), 2 * w (n + 2) + w n, w (n + 2) + 2 * w n]

/-- **One strictly increasing concave scoring scale can encode any bottom-entry winner path.**
Fix any desired binary sequence of winning names $A$ or $B$. Without changing any
original ranking, add one unanimously last candidate at a time. A single scale, bounded
between zero and four with positive strictly decreasing score increments, gives exactly
the requested strict winner after every extension. Neither $C$ nor any bottom entrant
can win. The scale is selected once for the whole sequence, not changed between slates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
on a profile. The bounded scale and prescribed winner sequence are constructed here. -/
theorem prescribe (chooseA : ℕ → Bool) : ∃ w : ℕ → ℝ, w 0=0 ∧ StrictMono w ∧
    (∀ n, 0≤w n ∧ w n<4 ∧ w (n + 2) - w (n + 1)<w (n + 1) - w n) ∧
      ∀ n, let p := tally w n; let champ : Fin 3 := if chooseA n then 0 else 1
        (∀ i, i≠champ → p i<p champ) ∧ ∀ j<n, 3 * w j<p champ := by
  let d : ℕ → ℝ := fun n => Nat.rec 1 (fun i x => if chooseA i then x / 4 else 3 * x / 4) n
  let w : ℕ → ℝ := fun n => Nat.rec 0 (fun i x => x + d i) n
  have ds n : d (n + 1)=if chooseA n then d n / 4 else 3 * d n / 4 := rfl
  have ws n : w (n + 1)=w n + d n := rfl
  have dp n : 0<d n := by
    induction n with
    | zero => norm_num [d]
    | succ n ih => rw [ds]; split <;> positivity
  have mono : StrictMono w := strictMono_nat_of_lt_succ fun n => by rw [ws]; linarith only [dp n]
  have cap n : w n + 4 * d n≤4 := by
    induction n with
    | zero => norm_num [w, d]
    | succ n ih => rw [ws, ds]; split <;> linarith only [ih, dp n]
  refine ⟨w, rfl, mono, ?_, ?_⟩
  · intro n; refine ⟨(show w 0=0 from rfl) ▸ mono.monotone (Nat.zero_le n),
      by linarith only [cap n, dp n], ?_⟩
    rw [ws (n + 1), ws n, ds]; split <;> linarith only [dp n]
  · intro n p champ; have bigger : w n<w (n + 1) := mono (Nat.lt_succ_self n)
    constructor
    · intro i ne; dsimp [champ] at ne ⊢; cases h : chooseA n <;> rw [h] at ne <;>
        fin_cases i <;> first
        | exact (ne rfl).elim
        | dsimp [p, tally]; rw [ws (n + 1), ws n, ds, h]; norm_num; linarith only [dp n]
    · intro j less; have h := mono less; dsimp [p, tally, champ]; split <;>
        dsimp <;> first
        | linarith only [h, bigger]
        | linarith only [h, mono (show n<n + 2 by omega)]

end MathlibExt.GameTheory.BottomEntryWinnerPath
