/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Pair approval summaries cannot identify a coverage committee -/

@[expose] public section
namespace MathlibExt.GameTheory.PairSummaryCoverage
open Finset

/-- **Count voters passing a test on their approval ballot.** The six candidates are
bits zero through five, so the possible ballots, including abstentions, are exactly
the integers from zero through 63. A histogram records how many voters submit each ballot.
A committee covers a voter when its bit mask intersects the voter's ballot.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, treats a voting
rule as a map on profiles. The approval summaries and coverage objective are defined here. -/
def tally (p : Fin 64 → ℕ) (test : Fin 64 → Bool) := ∑ i, if test i then p i else 0

/-- **Indistinguishable pair-approval summaries can elect completely disjoint committees.**
For every background multiplicity $t$, construct two electorates of $64t+16$ voters
with exactly the same number approving both members of each candidate pair. Repeated
indices include the single-candidate counts. Replacing only 16 ballots in a common
background suffices. Yet the unique three-seat slate maximizing represented voters is
bits zero through two in the first election and bits three through five in the second.
All 18 mixed three-seat slates are strictly worse than the winner in each electorate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns aggregation
of voter preferences. The two approval electorates and committee switch are constructed here. -/
theorem switch (t : ℕ) :
    let both := fun (a b : Fin 6) (v : Fin 64) => v.val.testBit a.val && v.val.testBit b.val
    let covered := fun (C v : Fin 64) => decide ((C.val &&& v.val) ≠ 0)
    let size := fun C : Fin 64 => (univ.filter fun a : Fin 6 => C.val.testBit a.val).card
    ∃ p q : Fin 64 → ℕ, tally p (fun _ => true)=64 * t + 16 ∧ tally q (fun _ => true)=64 * t + 16 ∧
      (∀ v, t≤p v ∧ p v≤t + 1 ∧ t≤q v ∧ q v≤t + 1) ∧
      (∀ a b, tally p (both a b)=tally q (both a b)) ∧
      ∀ C, size C=3 → (tally p (covered C)≤tally p (covered 7) ∧
        (tally p (covered C)=tally p (covered 7) ↔ C=7)) ∧
        tally q (covered C)≤tally q (covered 56) ∧
        (tally q (covered C)=tally q (covered 56) ↔ C=56) := by
  intro both covered size
  let odd := fun n : ℕ => decide (n % 8 ∈ [1, 2, 4, 7])
  let P := fun v : Fin 64 => (odd v.val && !odd (v.val / 8)).toNat
  let Q := fun v : Fin 64 => (!odd v.val && odd (v.val / 8)).toNat
  let ones := fun _ : Fin 64 => 1
  let add := fun (f : Fin 64 → ℕ) (v : Fin 64) => t + f v
  have count (f : Fin 64 → ℕ) test : tally (add f) test=t * tally ones test + tally f test := by
    dsimp [tally, ones, add]; rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl
    intro v _; split <;> simp_all
  have total : tally ones (fun _ => true)=64 ∧ tally P (fun _ => true)=16 ∧
      tally Q (fun _ => true)=16 := by decide
  have bounds : ∀ v, P v≤1 ∧ Q v≤1 := by decide
  have pairs : ∀ a b, tally P (both a b)=tally Q (both a b) := by decide
  have seats : size 7=3 ∧ size 56=3 := by decide
  have pattern : ∀ C, size C=3 → tally ones (covered C)=56 ∧
      tally P (covered C)=(if C=7 then 16 else if C=56 then 12 else 14) ∧
      tally Q (covered C)=(if C=56 then 16 else if C=7 then 12 else 14) := by decide
  refine ⟨add P, add Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [count, total.1, total.2.1, Nat.mul_comm]
  · rw [count, total.1, total.2.2, Nat.mul_comm]
  · intro v; dsimp [add]; have x := bounds v; omega
  · intro a b; rw [count, count, pairs]
  · intro C valid; have h := pattern C valid; have l := pattern 7 seats.1
    have r := pattern 56 seats.2
    simp only [count, h.1, l.1, r.1, h.2.1, h.2.2, l.2.1, r.2.2, ite_true]
    by_cases left : C=7 <;> by_cases right : C=56 <;> simp [left, right] at *

end MathlibExt.GameTheory.PairSummaryCoverage
