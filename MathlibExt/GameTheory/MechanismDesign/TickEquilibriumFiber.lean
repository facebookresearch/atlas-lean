/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Counting pure bid profiles realizing a prescribed first-price outcome -/

@[expose] public section
namespace MathlibExt.GameTheory.TickEquilibriumFiber
open Finset

/-- **Winning against the recorded rival bids.** Bids are nonnegative integers, each bid
increment is one unit, and the designated winner pays its own bid. A rival with higher
tie priority must bid strictly below the designated winner. A lower-priority rival may
tie. The priority flags refer to one fixed strict priority order and one designated bidder.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.8, p. 167, uses the first-price rule.
The priority-aware winning test on an integer grid is defined here. -/
def Wins {I : Type*} (early : I → Bool) (b : I → ℕ) (p : ℕ) :=
  ∀ i, b i < p + (if early i then 0 else 1)

open scoped Classical in
/-- **Number of pure equilibria with a fixed winner and positive price.** Fix a positive
integer bid $p$ by the winner of value $v$. Each higher-priority rival must have value at
most $p$ and each lower-priority rival at most $p+1$; the winner must have $v≥p$. If these
conditions fail the count is zero. Otherwise put $h_i=p$ for higher-priority rivals and
$h_i=p+1$ for lower-priority rivals. Of all $\prod_i h_i$ winning rival-bid vectors,
exactly $\prod_i(h_i-1)$ still allow the winner to win one tick cheaper. Subtracting these
counts gives the number of equilibria. Bids above a rival's own value are permitted, a
loser earns zero, and indifferent deviations are not profitable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.8, p. 167, concerns a first-price
auction. The equilibrium fibers at fixed positive prices are counted here. -/
theorem census {I : Type*} [Fintype I] (early : I → Bool) (v : ℕ) (val : I → ℕ)
    (p : ℕ) (pos : 0 < p) :
    let cap := fun i => p + (if early i then 0 else 1)
    let ok := p ≤ v ∧ ∀ i, val i ≤ cap i
    let eqm := fun b : I → ℕ => Wins early b p ∧
      (∀ q : ℕ, (if Wins early b q then (v:ℤ) - q else 0) ≤ (v:ℤ) - p) ∧
      ∀ i (q : ℕ), (if cap i ≤ q then (val i:ℤ) - q else 0) ≤ 0
    ∃ S : Finset (I → ℕ), (∀ b, b ∈ S ↔ eqm b) ∧
      S.card=(if ok then (∏ i, cap i) - (∏ i, (cap i - 1)) else 0) := by
  classical
  intro cap ok eqm
  let A := Fintype.piFinset (fun i => range (cap i))
  let B := Fintype.piFinset (fun i => range (cap i - 1))
  have a b : b ∈ A ↔ Wins early b p := by simp [A, Wins, cap, Fintype.mem_piFinset]
  have ck i : cap i - 1=(p - 1) + (if early i then 0 else 1) := by dsimp [cap]; split_ifs <;> omega
  have lower b : b ∈ B ↔ Wins early b (p - 1) := by simp [B, Wins, Fintype.mem_piFinset, ck]
  have mono {b q k} (w : Wins early b q) (le : q ≤ k) : Wins early b k := by
    intro i; exact (w i).trans_le (Nat.add_le_add_right le _)
  have sub : B ⊆ A := fun b h => (a b).2 (mono ((lower b).1 h) (Nat.sub_le ..))
  have desc b : eqm b ↔ ok ∧ b ∈ A ∧ b ∉ B := by
    constructor
    · rintro ⟨w, no, rest⟩; refine ⟨⟨?_, ?_⟩, (a b).2 w, ?_⟩
      · have z := no 0; split_ifs at z <;> omega
      · intro i; have z := rest i (cap i); simp only [le_refl, ite_true] at z; omega
      · intro h; have z := no (p - 1); simp only [(lower b).1 h, ite_true] at z; omega
    · rintro ⟨⟨pv, vr⟩, w, notB⟩; refine ⟨(a b).1 w, ?_, ?_⟩
      · intro q; split_ifs with h
        · have le : p ≤ q := by by_contra! bad; exact notB ((lower b).2 (mono h (by omega)))
          omega
        · omega
      · intro i q; have z := vr i; split_ifs <;> omega
  by_cases yes : ok
  · refine ⟨A\B, fun b => by rw [desc]; simp [yes], ?_⟩
    simp only [yes, ite_true, card_sdiff_of_subset sub, A, B, Fintype.card_piFinset, card_range]
  · exact ⟨∅, fun b => by rw [desc]; simp [yes], by simp [yes]⟩

end MathlibExt.GameTheory.TickEquilibriumFiber
