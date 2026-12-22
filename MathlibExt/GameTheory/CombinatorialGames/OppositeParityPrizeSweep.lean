/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Capturing both opposite-parity prizes by taking row ends -/

@[expose] public section
namespace MathlibExt.GameTheory.OppositeParityPrizeSweep

/-- **Can the first player force both prizes from a row by taking ends?** There are
$l$ empty tokens before the first prize, $b$ between the prizes and $r$ after the
second one. The Boolean turn is true for the player seeking the sweep. With no prize
exposed, one favorable next state suffices on that player's turn; both are necessary
on the rival's. An exposed prize must be taken immediately to force a sweep. If two
are exposed at once the rival cannot be denied one. Once one is taken, ordinary
one-prize end play decides who wins the remaining prize.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.3, p. 13, describes legal
strategic choices. The end-selection rules and the two-prize objective are defined here. -/
def sweep : Option ℕ → ℕ → ℕ → Bool → Bool
  | none, 0, _, t => t
  | none, _ + 1, 0, t => t
  | none, l + 1, r + 1, true => sweep none l (r + 1) false || sweep none (l + 1) r false
  | none, l + 1, r + 1, false => sweep none l (r + 1) true && sweep none (l + 1) r true
  | some _, 0, 0, _ => false
  | some b, 0, r + 1, t => t && sweep none b (r + 1) false
  | some b, l + 1, 0, t => t && sweep none (l + 1) b false
  | some b, l + 1, r + 1, true => sweep (some b) l (r + 1) false || sweep (some b) (l + 1) r false
  | some b, l + 1, r + 1, false => sweep (some b) l (r + 1) true && sweep (some b) (l + 1) r true
termination_by phase l r _ => (phase.isSome.toNat, l + r)
decreasing_by all_goals (simp_wf; decreasing_trivial)

/-- **An opening player sweeps opposite-parity prizes only at an exposed end.**
On an even row the prize positions have opposite parity precisely when the number of
tokens between them is even. Under these two parity restrictions a sweep is possible
exactly when one prize, but not the other, starts exposed and at least one blank
separates the prizes. In particular arbitrarily many leading and trailing blanks can
prevent the sweep even though no prize value or parity changes. The criterion concerns
winning *both*, not the standard guarantee for the total value of one parity class.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.3, p. 13, concerns strategy at
legal positions. The boundary and interior classification for this objective is proved here. -/
theorem ends (l b r : ℕ) (opposite : b % 2 = 0) (even : (l + b + r) % 2 = 0) :
    sweep (some b) l r true=true ↔ 0<b ∧ ((l=0 ∧ 0<r) ∨ (r=0 ∧ 0<l)) := by
  have single a c : ∀ t : Bool, sweep none a c t=
      decide ((a=0 ∨ c=0 ∨ (a + c) % 2=1) ↔ t=true) := by
    induction k : a + c using Nat.strong_induction_on generalizing a c with
    | ind k ih =>
      intro t; cases a with
      | zero => cases t <;> simp [sweep]
      | succ a =>
        cases c with
        | zero => cases t <;> simp [sweep]
        | succ c =>
          have l := ih (a + (c + 1)) (by omega) a (c + 1) rfl
          have r := ih ((a + 1) + c) (by omega) (a + 1) c rfl
          have oe : (a + (c + 1)) % 2=1 ↔ (a + c) % 2=0 := by omega
          have eo : ((a + 1) + c) % 2=1 ↔ (a + c) % 2=0 := by omega
          cases t <;> rw [sweep, l, r] <;> by_cases aa : a=0 <;> by_cases cc : c=0 <;>
            by_cases ev : (a + c) % 2=0 <;> simp [aa, cc, oe, eo, ev] <;> omega
  have cold a c : ∀ t : Bool,
      (t=true → (a + c) % 2=0) → (t=false → (a + c) % 2=1) →
        sweep (some b) (a + 1) (c + 1) t=false := by
    induction k : a + c using Nat.strong_induction_on generalizing a c with
    | ind k ih =>
      intro t; cases t with
      | true =>
        intro pe _; have e := pe rfl; rw [sweep, Bool.or_eq_false_iff]; constructor
        · cases a with
          | zero => simp [sweep]
          | succ a => exact ih (a + c) (by omega) a c rfl false (by simp) (by intro; omega)
        · cases c with
          | zero => simp [sweep]
          | succ c => exact ih (a + c) (by omega) a c rfl false (by simp) (by intro; omega)
      | false =>
        intro _ po; have e := po rfl; rw [sweep]
        cases a with
        | zero =>
          cases c with
          | zero => omega
          | succ c => rw [ih (0 + c) (by omega) 0 c rfl true (by intro; omega) (by simp)]; simp
        | succ a => rw [ih (a + c) (by omega) a c rfl true (by intro; omega) (by simp)]; simp
  cases l with
  | zero =>
    cases r with
    | zero => simp [sweep]
    | succ r => simp [sweep, single]; omega
  | succ l =>
    cases r with
    | zero => simp [sweep, single]; omega
    | succ r => rw [cold l r true (by intro; omega) (by simp)]; simp

end MathlibExt.GameTheory.OppositeParityPrizeSweep
