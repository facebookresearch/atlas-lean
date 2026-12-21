/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Service relocation with at most two claims -/

@[expose] public section
namespace MathlibExt.GameTheory.TwoClaimRelocation

/-- **Travel compensation outside an acceptable interval.** A client accepts every
location in its closed service window at no charge. Moving to the left or right
requires compensation equal to the extra distance beyond the nearest endpoint.
Amount and distance use the same units. Different clients may have different windows.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares joint and
individual resources. The window-based travel compensation is specified here. -/
def claim (l u x : ℝ) := max 0 (max (l - x) (x - u))

/-- **The least two-claim reserve accounts for losses on both sides of a move.**
Each client quotes left and right limits on a line. For nonempty windows the claim
is distance to the window; the same maximum of the two excesses is used even for
reversed limits. For every ordered pair of distinct
clients allow both to claim. Supply the greatest left endpoint $L$, the least right
endpoint $U$, the greatest left-endpoint pair sum $P$, the least right-endpoint pair
sum $Q$, and the greatest cross-client gap $M$ from a left endpoint to another right
endpoint. Each extremum is attained. A budget $b$ covers all pairs at location $x$
exactly when $b≥0$, $b≥M$, and $x$ lies between the larger of $L-b,(P-b)/2$ and the
smaller of $U+b,(Q+b)/2$. The least possible reserve over all real locations is the
maximum of zero, $M$, and the four budgets where one of these lower bounds meets one
of the two upper bounds. Locations and reserve are not constrained to whole units.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, uses individual
participation values. The worst-pair relocation cost is derived here. -/
theorem locations {I : Type*} (l u : I → ℝ) (L U P Q M : ℝ)
    (left : IsGreatest (Set.range l) L) (right : IsLeast (Set.range u) U)
    (p : IsGreatest {z | ∃ i j, i≠j ∧ z=l i + l j} P)
    (q : IsLeast {z | ∃ i j, i≠j ∧ z=u i + u j} Q)
    (mixed : IsGreatest {z | ∃ i j, i≠j ∧ z=l i - u j} M) :
    let ok := fun x b => ∀ i j, i≠j → claim (l i) (u i) x + claim (l j) (u j) x≤b
    let low := fun b : ℝ => max (L - b) ((P - b) / 2)
    let high := fun b : ℝ => min (U + b) ((Q + b) / 2)
    let K := max (max 0 M) (max (max ((L - U) / 2) ((2 * L - Q) / 3))
      (max ((P - 2 * U) / 3) ((P - Q) / 2)))
    (∀ x b, ok x b ↔ 0≤b ∧ M≤b ∧ low b≤x ∧ x≤high b) ∧
      IsLeast {b | ∃ x, ok x b} K := by
  intro ok low high K
  obtain ⟨i₀, il⟩ := left.1; obtain ⟨j₀, ju⟩ := right.1
  obtain ⟨v, w, vw, pe⟩ := p.1; obtain ⟨s, t, st, qe⟩ := q.1; obtain ⟨a, c, ac, me⟩ := mixed.1
  have other (i : I) : ∃ j, i≠j := by by_cases h : i=v; exacts [⟨w, h ▸ vw⟩,⟨v, h⟩]
  have sides i x : 0≤claim (l i) (u i) x ∧ l i - x≤claim (l i) (u i) x ∧
      x - u i≤claim (l i) (u i) x := by
    dsimp [claim]; exact ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  have fit x b : ok x b ↔ 0≤b ∧ M≤b ∧ low b≤x ∧ x≤high b := by
    constructor
    · intro h; obtain ⟨m, im⟩ := other i₀; obtain ⟨k, jk⟩ := other j₀
      refine ⟨by linarith only [h v w vw, (sides v x).1, (sides w x).1], ?_,
        max_le ?_ ?_, le_min ?_ ?_⟩
      · linarith only [h a c ac, (sides a x).2.1, (sides c x).2.2, me]
      · linarith only [h i₀ m im, (sides i₀ x).2.1, (sides m x).1, il]
      · linarith only [h v w vw, (sides v x).2.1, (sides w x).2.1, pe]
      · linarith only [h j₀ k jk, (sides j₀ x).2.2, (sides k x).1, ju]
      · linarith only [h s t st, (sides s x).2.2, (sides t x).2.2, qe]
    · rintro ⟨nn, mm, lo, hi⟩ i j ne
      have ll := max_le_iff.mp lo; have uu := le_min_iff.mp hi
      have pi := p.2 ⟨i, j, ne, rfl⟩; have qi := q.2 ⟨i, j, ne, rfl⟩
      have m1 := mixed.2 ⟨i, j, ne, rfl⟩; have m2 := mixed.2 ⟨j, i, ne.symm, rfl⟩
      have li := left.2 ⟨i, rfl⟩; have lj := left.2 ⟨j, rfl⟩
      have ui := right.2 ⟨i, rfl⟩; have uj := right.2 ⟨j, rfl⟩
      dsimp [claim]; rcases le_total (l i - x) (x - u i) with h | h <;>
        rcases le_total (l j - x) (x - u j) with k|k <;>
        simp only [max_def] <;> split_ifs <;>
        linarith only [ll.1, ll.2, uu.1, uu.2, pi, qi, m1, m2, li, lj, ui, uj, mm, nn]
  have allows b : (∃ x, ok x b) ↔ K≤b := by
    have room : low b≤high b ↔ (L - U) / 2≤b ∧ (2 * L - Q) / 3≤b ∧
        (P - 2 * U) / 3≤b ∧ (P - Q) / 2≤b := by
      dsimp [low, high]; simp only [max_le_iff, le_min_iff]; constructor
      · rintro ⟨⟨p, q⟩,⟨r, s⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨p, q, r, s⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    dsimp [K]; simp only [max_le_iff]; constructor
    · rintro ⟨x, h⟩; obtain ⟨nn, mm, lx, xu⟩ := (fit ..).1 h
      obtain ⟨a, b, c, d⟩ := room.1 (lx.trans xu); exact ⟨⟨nn, mm⟩,⟨a, b⟩, c, d⟩
    · rintro ⟨⟨nn, mm⟩,⟨a, b⟩, c, d⟩
      exact ⟨low _, (fit ..).2 ⟨nn, mm, le_rfl, room.2 ⟨a, b, c, d⟩⟩⟩
  exact ⟨fit, (allows K).2 le_rfl, fun b hb => (allows b).1 hb⟩

end MathlibExt.GameTheory.TwoClaimRelocation
