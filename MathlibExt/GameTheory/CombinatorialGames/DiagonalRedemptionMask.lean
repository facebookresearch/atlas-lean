/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Propagation of one changed redemption on a rook board -/

@[expose] public section
namespace MathlibExt.GameTheory.DiagonalRedemptionMask

/-- **Swap starts beyond a single edited redemption square.** In the two-heap game
one may lower either heap; a marked positive diagonal also offers an immediate
win. Take its adjacent-pair description of losing boards as input: when a free
marked row starts a pair, it trades its losing column with the next row, which
cannot itself start a pair. Work from a free positive row, before and after adding
a mark there. Its starting status is $s$ and the mark one row further on is $M_0$,
then $M_1$, and so on. All earlier pairings are held fixed. This recursion records
whether each subsequent row starts a pair, not an independent choice at each row.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4, p. 14, distinguishes
winning and losing positions. The edited redemption rule is specified here. -/
def starts (M : ℕ → Bool) (s : Bool) : ℕ → Bool
  | 0 => s
  | k + 1 => M k && !(starts M s k)

/-- **One effective redemption edit changes losing replies exactly through the next clear row.**
Compare a free positive row without a mark to the same row with a mark, keeping
the entire suffix fixed. Measure its losing column by its signed displacement from
the row index: $+1$ for a pair start, $-1$ for the paired successor, zero otherwise.
The edited row changes, and the row $k+1$ beyond it changes exactly when all the
first $k$ suffix marks are present. The first clear suffix row itself still changes,
but every later row agrees again. For every $L≥2$ a single edit can change exactly
$L$ consecutive losing replies, with identical replies everywhere afterward. An
unbroken suffix changes replies arbitrarily far away. These are comparisons of two
boards, not an inverse test for which marks fit one fixed losing-position diagram.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4, p. 14, supplies the
outcome context. The exact extent of sensitivity to a single edit is derived here. -/
theorem disturbance :
    let shift := fun (M : ℕ → Bool) (s : Bool) (i : ℕ) => match i with
      | 0 => if s then (1:ℤ) else 0
      | k + 1 => if starts M s k then -1 else if M k then 1 else 0
    let changes := fun M k => shift M true k≠shift M false k
    (∀ M, changes M 0 ∧ ∀ k, changes M (k + 1) ↔ ∀ j<k, M j=true) ∧
      (∀ L : ℕ, 2≤L → ∃ M,∀ i, changes M i ↔ i<L) ∧ ∀ i, changes (fun _ => true) i := by
  intro shift changes
  have edges M k : starts M true k≠starts M false k ↔ ∀ j<k, M j=true := by
    induction k with
    | zero => simp [starts]
    | succ k ih =>
      have diff : starts M true (k + 1)≠starts M false (k + 1) ↔
          starts M true k≠starts M false k ∧ M k=true := by
        rw [starts, starts]; cases M k <;> cases starts M true k <;>
          cases starts M false k <;> decide
      rw [diff, ih]; constructor
      · rintro ⟨earlier, last⟩ j lt; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|e
        · exact earlier j l
        · exact e ▸ last
      · intro all; exact ⟨fun j lt => all j (Nat.lt_succ_of_lt lt), all k (Nat.lt_succ_self k)⟩
  have rule M k : changes M (k + 1) ↔ ∀ j<k, M j=true := by
    rw [← edges]; dsimp only [changes, shift]
    cases starts M true k <;> cases starts M false k <;> cases M k <;> decide
  refine ⟨fun M => ⟨by change (1:ℤ)≠0; decide, rule M⟩, ?_, ?_⟩
  · intro L width; let M := fun k : ℕ => decide (k + 2<L)
    refine ⟨M, ?_⟩; intro i; cases i with
    | zero => exact iff_of_true (by change (1:ℤ)≠0; decide) (by omega)
    | succ k =>
      rw [rule]; simp only [M, decide_eq_true_eq]; constructor
      · intro all; by_contra no; have h := all (L - 2) (by omega); omega
      · intro h j lt; omega
  · intro i; cases i with
    | zero => change (1:ℤ)≠0; decide
    | succ k => exact (rule _ _).2 (fun _ _ => rfl)

end MathlibExt.GameTheory.DiagonalRedemptionMask
