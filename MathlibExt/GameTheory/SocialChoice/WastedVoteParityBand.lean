/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Signed wasted-vote gaps with unobserved district turnouts -/

@[expose] public section
namespace MathlibExt.GameTheory.WastedVoteParityBand
open Finset

/-- **A district's first-party votes and signed wasted votes.** A district has turnout
$2s+1$, so victory requires $s+1$ votes. Choose the winner and a number $u$ between
zero and $s$. If the first party wins it takes $s+1+u$ votes; otherwise it takes $u$.
Every possible vote split has precisely one such description. A loser's votes and a
winner's votes beyond the winning threshold are wasted. The signed tally subtracts the
first party's wasted votes from the second party's. All natural differences used for
vote counts are nonnegative in a valid district.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, describes plurality.
The odd-turnout district and wasted-vote accounting are defined here. -/
def district (won : Bool) (s u : ℕ) : ℕ × ℤ :=
  let x := if won then s + 1 + u else u; let y := 2 * s + 1 - x
  (x, if won then (y : ℤ) - (x - (s + 1) : ℕ) else ((y - (s + 1) : ℕ) : ℤ) - x)

private noncomputable def pile {T : Type*} [Nonempty T] (v : ℕ) (i : T) : ℕ := by
  classical exact if i=Classical.arbitrary T then v else 0

private theorem sum_pile {T : Type*} [Fintype T] [Nonempty T] (v : ℕ) : ∑ i : T, pile v i=v := by
  classical simp [pile]

/-- **Exact parity band and turnout inverse.** Fix two nonempty finite sets of districts,
one won by each party. Write $m$ for the first party's seat count, $K$ for the total
number of turnout pairs beyond one voter per district, and $V$ for its popular vote.
The feasible signed wasted-vote differences are exactly $K+2h+2m-2V$, where the integer
$h$ ranges from the nonnegative difference $V-(m+K)$ to $\min(K,V-m)$, subject to
$m≤V$. Here $h$ counts the turnout pairs in first-party districts, so the signed tally
recovers their turnout $m+2h$. Every step of two in this band is realized by actual
integer district tallies with the specified winners. The interval may be empty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, gives the vote rule.
The aggregate waste parity band and inverse turnout calculation are derived here. -/
theorem band {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (K V : ℕ) (G : ℤ) :
    let m := Fintype.card A
    let valid := fun (s u : A → ℕ) (t v : B → ℕ) => (∀ i, u i ≤ s i) ∧ (∀ j, v j ≤ t j) ∧
      (∑ i, s i) + (∑ j, t j)=K ∧ (∑ i, (district true (s i) (u i)).1)+
        (∑ j, (district false (t j) (v j)).1)=V ∧ (∑ i, (district true (s i) (u i)).2)+
        (∑ j, (district false (t j) (v j)).2)=G
    ((∃ s u t v, valid s u t v) ↔ m ≤ V ∧ ∃ h : ℕ, V - (m + K) ≤ h ∧ h ≤ min K (V - m) ∧
      G=(K : ℤ) + 2 * h + 2 * m - 2 * V) ∧
      (∀ s u t v, valid s u t v → (∑ i, (2 * (s i : ℤ) + 1))=G - K - m + 2 * V) := by
  classical
  intro m valid
  have votes (s u : A → ℕ) (t v : B → ℕ) :
      (∑ i, (district true (s i) (u i)).1) + (∑ j, (district false (t j) (v j)).1)=
        (∑ i, s i) + m + (∑ i, u i) + (∑ j, v j) := by simp [district, sum_add_distrib, m]
  have localGap w s u (h : u ≤ s) : (district w s u).2=(s : ℤ) - 2 * u := by
    cases w <;> dsimp [district] <;> omega
  have waste (s u : A → ℕ) (t v : B → ℕ) (x : ∀ i, u i ≤ s i) (y : ∀ j, v j ≤ t j) :
      (∑ i, (district true (s i) (u i)).2) + (∑ j, (district false (t j) (v j)).2)=
        ((∑ i, s i : ℕ) : ℤ) + (∑ j, t j : ℕ) - 2 * ((∑ i, u i : ℕ) + (∑ j, v j : ℕ) : ℕ) := by
    simp_rw [fun i => localGap true (s i) (u i) (x i), fun j => localGap false (t j) (v j) (y j)]
    push_cast; simp only [sum_sub_distrib,← mul_sum]; ring
  have recover s u t v (ok : valid s u t v) :
      G=(K : ℤ) + 2 * (∑ i, s i : ℕ) + 2 * m - 2 * V := by
    obtain ⟨x, y, k, p, g⟩ := ok; rw [votes] at p; rw [waste _ _ _ _ x y] at g
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨s, u, t, v, ok⟩; have eq := recover _ _ _ _ ok; obtain ⟨x, y, k, p, _⟩ := ok
    rw [votes] at p; have a := sum_le_sum (fun i (_ : i ∈ univ) => x i)
    have b := sum_le_sum (fun j (_ : j ∈ univ) => y j)
    exact ⟨by omega,∑ i, s i, by omega, le_min (by omega) (by omega), eq⟩
  · rintro ⟨mv, h, low, high, eq⟩; obtain ⟨hk, hv⟩ := le_min_iff.mp high
    let e := V - (m + h); let f := min h e; let g := e - f
    have le : e ≤ K := by dsimp [e]; omega
    have fg : f + g=e := by dsimp [f, g]; omega
    have okf : f ≤ h := min_le_left ..; have okg : g ≤ K - h := by dsimp [f, g]; omega
    let s : A → ℕ := pile h; let t : B → ℕ := pile (K - h)
    let u : A → ℕ := pile f; let v : B → ℕ := pile g
    have x i : u i ≤ s i := by dsimp [u, s, pile]; split_ifs <;> omega
    have y j : v j ≤ t j := by dsimp [v, t, pile]; split_ifs <;> omega
    refine ⟨s, u, t, v, x, y, ?_, ?_, ?_⟩
    · dsimp [s, t]; rw [sum_pile, sum_pile]; omega
    · rw [votes]; dsimp [s, t, u, v]; rw [sum_pile, sum_pile, sum_pile]; dsimp [e] at fg; omega
    · rw [waste _ _ _ _ x y]; dsimp [s, t, u, v]
      rw [sum_pile, sum_pile, sum_pile, sum_pile]; dsimp [e] at fg; omega
  · intro s u t v ok; have e := recover _ _ _ _ ok
    rw [sum_add_distrib,← mul_sum]; push_cast at e; simp [m] at e ⊢; omega

end MathlibExt.GameTheory.WastedVoteParityBand
