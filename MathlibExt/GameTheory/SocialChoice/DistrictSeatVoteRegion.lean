/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Feasible seat counts in two-candidate district elections -/

@[expose] public section
namespace MathlibExt.GameTheory.DistrictSeatVoteRegion

open Finset

private theorem fill {I : Type*} (S : Finset I) (l h : I → ℕ)
    (ord : ∀ i, l i ≤ h i) (V : ℕ) (low : (∑ i ∈ S, l i) ≤ V) (high : V ≤ ∑ i ∈ S, h i) :
    ∃ v : I → ℕ, (∀ i ∈ S, l i ≤ v i ∧ v i ≤ h i) ∧ (∑ i ∈ S, v i) = V := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty => simp_all
  | @insert i S hi ih =>
    rw [sum_insert hi] at low high
    let z := max (l i) (V-∑ j ∈ S, h j)
    have rest := sum_le_sum (s := S) fun j _ => ord j
    have hz : l i ≤ z ∧ z ≤ h i ∧ z ≤ V := by dsimp [z]; have := ord i; omega
    obtain ⟨v, ok, total⟩ := ih (V - z) (by dsimp [z]; omega) (by dsimp [z]; omega)
    refine ⟨fun j => if j=i then z else v j, ?_, ?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl|mem
      · simp [hz.1, hz.2.1]
      · have neq : j ≠ i := fun e => hi (e ▸ mem); simp [neq, ok j mem]
    · rw [sum_insert hi]; simp only [ite_true]
      have e : (∑ j ∈ S, if j=i then z else v j) = ∑ j ∈ S, v j := by
        apply sum_congr rfl; intro j hj; rw [ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]
      rw [e, total]; omega

/-- **District victories attainable at fixed total support.** Each district has turnout
$n_i$ and the candidate wins it exactly at $t_i$ votes or more, with $1≤t_i≤n_i$. For a
specified set $S$ of victories, the least total support is the sum of thresholds inside $S$.
The greatest is full turnout inside $S$ plus the sum of $t_i-1$ outside. Every integer total
between these extrema is possible. Only the aggregate number of votes is prescribed, not
where individual voters reside. The two candidates exhaust the valid votes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, describes plurality.
The fixed-total district characterization is proved here. -/
theorem district {I : Type*} [Fintype I] [DecidableEq I] (n t : I → ℕ) (S : Finset I)
    (pos : ∀ i, 0 < t i) (ord : ∀ i, t i ≤ n i) (V : ℕ) :
    (∃ v : I → ℕ, (∀ i, v i ≤ n i ∧ (i ∈ S ↔ t i ≤ v i)) ∧ (∑ i, v i) = V) ↔
      (∑ i, if i ∈ S then t i else 0) ≤ V ∧ V ≤ ∑ i, if i ∈ S then n i else t i - 1 := by
  let L := fun i => if i ∈ S then t i else 0
  let H := fun i => if i ∈ S then n i else t i - 1
  have box (v : I → ℕ) (i : I) : (L i ≤ v i ∧ v i ≤ H i) ↔
      v i ≤ n i ∧ (i ∈ S ↔ t i ≤ v i) := by
    dsimp [L, H]; have := pos i; have := ord i; by_cases mem : i ∈ S <;> simp [mem] <;> omega
  constructor
  · rintro ⟨v, ok, rfl⟩
    exact ⟨sum_le_sum (fun i _ => ((box v i).2 (ok i)).1),
      sum_le_sum (fun i _ => ((box v i).2 (ok i)).2)⟩
  · rintro ⟨lo, hi⟩
    have bounds (i) : L i ≤ H i := by dsimp [L, H]; split_ifs <;> simp [ord]
    obtain ⟨v, ok, total⟩ := fill univ L H bounds V lo hi
    exact ⟨v, fun i => (box v i).1 (ok i (mem_univ _)), total⟩

/-- **Seat–vote region for equally sized odd districts.** In $N$ districts with $2m+1$
votes each, a two-candidate majority requires $m+1$ votes in a district. Exactly $k$ seats
can coexist with total vote $V$ if and only if $k≤N$ and
$k(m+1)≤V≤k(2m+1)+(N-k)m$. Here $N-k$ is the number of losing districts for a feasible
seat count. The result includes unanimous districts, zero seats, a clean sweep and no
districts. There are no divisibility conditions between the bounds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, gives plurality voting.
This exact seat and popular-vote region is proved here. -/
theorem seats (N m k V : ℕ) :
    (∃ S : Finset (Fin N), S.card=k ∧ ∃ v : Fin N → ℕ,
      (∀ i, v i ≤ 2 * m + 1 ∧ (i ∈ S ↔ m + 1 ≤ v i)) ∧ (∑ i, v i) = V) ↔
      k ≤ N ∧ k * (m + 1) ≤ V ∧ V ≤ k * (2 * m + 1) + (N - k) * m := by
  have sums (S : Finset (Fin N)) (a b : ℕ) :
      (∑ i, if i ∈ S then a else b) = S.card * a + (N - S.card) * b := by
    rw [sum_ite]
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.filter_notMem_eq_sdiff]
  have test (S : Finset (Fin N)) := district (fun _ : Fin N => 2 * m + 1) (fun _ => m + 1) S
    (fun _ => by omega) (fun _ => by omega) V
  constructor
  · rintro ⟨S, rfl, v, h, t⟩; have lim := (test S).1 ⟨v, h, t⟩
    simp only [sums, Nat.add_sub_cancel, mul_zero, add_zero] at lim
    exact ⟨by simpa using S.card_le_univ, lim⟩
  · rintro ⟨kn, lo, hi⟩; obtain ⟨S, _, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N)))
      (by simpa using kn)
    refine ⟨S, size, (test S).2 ?_⟩
    simp only [sums, size, Nat.add_sub_cancel, mul_zero, add_zero]; exact ⟨lo, hi⟩

end MathlibExt.GameTheory.DistrictSeatVoteRegion
