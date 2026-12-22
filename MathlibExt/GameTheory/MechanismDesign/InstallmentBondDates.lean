/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Designing the two binding dates of a bilateral performance bond -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InstallmentBondDates

/-- **Both parties' exit tests under one installment price.** There are $n$ unit
shipments, numbered from zero. At the start of shipment $t<n$ the seller's remaining
cost is $C_t$ and the buyer's remaining value is $V_t$. Each can exit by forfeiting
its own refundable bond $D$. Continuing to the end at price $p$ per shipment must
beat exit for both at every date, allowing indifference. Bonds are nonnegative and
no discounting or interim change in the price is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
payoff comparisons. The continuation accounts and exit terms are specified here. -/
def sustainable (n : ℕ) (C V : ℕ → ℝ) (p D : ℝ) :=
  0≤D ∧ ∀ t<n, C t - ((n : ℝ) - t) * p≤D ∧ ((n : ℝ) - t) * p - V t≤D

/-- **Positive gains on every shipment do not bound the required common bond.**
Fix any finite number of shipments and two distinct dates $i,j$ strictly before the
end. Prescribe any strictly positive real amount $B$. There are declining remaining
cost and value accounts, both zero at maturity, with positive cost for each shipment
and buyer value exactly one above cost on each shipment. A positive flat price and
equal bonds $B$ sustain the entire contract. No smaller common bond works at any real
flat price; the minimizing price is unique. Only the seller at $i$ and the buyer at
$j$ are indifferent to exit at these least-bond terms. Dates outside the contract
place no restrictions on the accounts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The construction with prescribed binding dates and bond is derived here. -/
theorem prescribe (n i j : ℕ) (first : i < n) (second : j < n) (diff : i ≠ j)
    (B : ℝ) (bond : 0 < B) :
    ∃ C V : ℕ → ℝ,∃ P : ℝ, 0<P ∧ C n=0 ∧ V n=0 ∧
      (∀ t<n, C (t + 1)<C t ∧ V t - V (t + 1)=C t - C (t + 1) + 1) ∧ sustainable n C V P B ∧
      (∀ p D, sustainable n C V p D → B≤D ∧ (D=B → p=P)) ∧
      ∀ t<n, (C t - ((n : ℝ) - t) * P=B ↔ t=i) ∧ (((n : ℝ) - t) * P - V t=B ↔ t=j) := by
  let w := fun t : ℕ => (n : ℝ) - t
  let f := fun t : ℕ => if t=i then B else if t=j then -B - w t else 0
  let P : ℝ := 2 * B + n + 1
  let C := fun t => w t * P + f t
  let V := fun t => C t + w t
  have pos t (ht : t<n) : 0<w t := sub_pos.mpr (by exact_mod_cast ht)
  have bounds t (ht : t≤n) : -B - n≤f t ∧ f t≤B := by
    dsimp [f, w]; have z : (t : ℝ)≤n := by exact_mod_cast ht
    have nn : (0 : ℝ)≤t := Nat.cast_nonneg _
    split_ifs <;> constructor <;> linarith only [bond, z, nn]
  have gap t (ht : t<n) : C t - ((n : ℝ) - t) * P≤B ∧ ((n : ℝ) - t) * P - V t≤B := by
    dsimp [C, V, w, f]; have z : (t : ℝ)<n := by exact_mod_cast ht
    split_ifs <;> constructor <;> linarith only [z, bond]
  have pin t (ht : t<n) :
      (C t - ((n : ℝ) - t) * P=B ↔ t=i) ∧ (((n : ℝ) - t) * P - V t=B ↔ t=j) := by
    have z : (t : ℝ)<n := by exact_mod_cast ht
    dsimp [C, V, w, f]; by_cases a : t=i
    · have b : t≠j := fun e => diff (a.symm.trans e)
      rw [ite_eq_left a]
      exact ⟨iff_of_true (by ring) a, iff_of_false (by linarith only [z, bond]) b⟩
    · rw [ite_eq_right a]; by_cases b : t=j
      · rw [ite_eq_left b]
        exact ⟨iff_of_false (by linarith only [z, bond]) a, iff_of_true (by ring) b⟩
      · rw [ite_eq_right b]; exact ⟨iff_of_false (by linarith only [z, bond]) a,
          iff_of_false (by linarith only [z, bond]) b⟩
  refine ⟨C, V, P, by dsimp [P]; positivity, ?_, ?_, ?_,⟨bond.le, gap⟩, ?_, pin⟩
  · simp [C, w, f, first.ne', second.ne']
  · simp [V, C, w, f, first.ne', second.ne']
  · intro t ht; have u := (bounds t ht.le).1; have v := (bounds (t + 1) ht).2
    dsimp [V, C, w, P]; push_cast; constructor <;> linarith only [u, v]
  · intro p D ok; have a := (ok.2 i first).1; have b := (ok.2 j second).2
    have si := (pin i first).1.2 rfl; have sj := (pin j second).2.2 rfl
    have wl := pos i first; have wr := pos j second
    change 0<(n : ℝ) - i at wl; change 0<(n : ℝ) - j at wr
    rcases lt_trichotomy p P with lo|same|hi
    · have g := mul_pos wl (sub_pos.mpr lo); constructor
      · nlinarith only [g, si, a]
      · intro e; exfalso; nlinarith only [g, si, a, e]
    · subst p; exact ⟨by linarith only [a, si], fun _ => rfl⟩
    · have g := mul_pos wr (sub_pos.mpr hi); constructor
      · nlinarith only [g, sj, b]
      · intro e; exfalso; nlinarith only [g, sj, b, e]

end MathlibExt.GameTheory.InstallmentBondDates
