/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Adjacent promotions versus the pairwise deficit of a candidate -/

@[expose] public section
namespace MathlibExt.GameTheory.DistantCondorcetRepair

/-- **Places of the rivals in each of two ballots before inserting the challenger.**
There is a common leader and two disjoint ordered blocks of $k$ other rivals. In a
ballot with label $b$, the leader comes first, then block $b$, then the opposite block.
The numbers below start at zero. Initially insert the challenger immediately after the
first block; the third voter ranks the challenger first and so always supports it.
A promotion moves the challenger one place upward without changing other comparisons.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting
rule on profiles. The overlapping leader and disjoint ballot blocks are defined here. -/
def place {k : ℕ} (b : Bool) (r : Option (Bool × Fin k)) : ℕ :=
  match r with
  | none => 0
  | some (s, j) => if s=b then 1 + j.val else 1 + k + j.val

/-- **One missing head-to-head vote can cost arbitrarily many adjacent promotions.**
For any $k≥0$ the three displayed ballots have one rival above the challenger on two
ballots; every other rival is below it on two. Against the leader the majority deficit
is only one vote. Promote by $u,v$ places on the first two ballots, each at most $k+1$.
Natural subtraction in the insertion position is truncated at zero. A strict majority
against every rival is reached exactly when at least one ballot promotes all $k+1$
places. The least cost is $k+1$ and its only realizations spend the whole budget in
one ballot. Each rival ordering has distinct valid ranks, including for an empty block.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns profile
aggregation. The unbounded promotion cost for one missing vote is proved here. -/
theorem distance (k : ℕ) :
    let votes := fun (u v : ℕ) (r : Option (Bool × Fin k)) =>
      1 + (if k + 1 - u ≤ place false r then 1 else 0) + (if k + 1 - v ≤ place true r then 1 else 0)
    let wins := fun u v => ∀ r, 2 ≤ votes u v r
    (∀ b, Function.Injective (place (k := k) b) ∧ ∀ r, place (k := k) b r ≤ 2 * k) ∧
      votes 0 0 none=1 ∧ (∀ r : Bool × Fin k, votes 0 0 (some r)=2) ∧
      (∀ u v, u ≤ k + 1 → v ≤ k + 1 → (wins u v ↔ u=k + 1 ∨ v=k + 1)) ∧
      IsLeast {s | ∃ u v, u ≤ k + 1 ∧ v ≤ k + 1 ∧ wins u v ∧ s=u + v} (k + 1) ∧
      ∀ u v, u + v=k + 1 → (wins u v ↔ (u=k + 1 ∧ v=0) ∨ (u=0 ∧ v=k + 1)) := by
  intro votes wins
  have ranks b : Function.Injective (place (k := k) b) ∧ ∀ r, place (k := k) b r ≤ 2 * k := by
    constructor
    · intro x y e; rcases x with _|⟨s, i⟩ <;> rcases y with _|⟨t, j⟩
      · rfl
      · simp only [place] at e; split at e <;> omega
      · simp only [place] at e; split at e <;> omega
      · cases b <;> cases s <;> cases t <;> simp [place] at e ⊢ <;> omega
    · rintro (_|⟨s, i⟩)
      · simp [place]
      · dsimp [place]; split <;> omega
  have char u v (hu : u ≤ k + 1) (hv : v ≤ k + 1) : wins u v ↔ u=k + 1 ∨ v=k + 1 := by
    constructor
    · intro h; have top := h none
      change 2 ≤ 1 + (if k + 1 - u ≤ 0 then 1 else 0) + (if k + 1 - v ≤ 0 then 1 else 0) at top
      by_cases a : k + 1 - u ≤ 0 <;> by_cases b : k + 1 - v ≤ 0 <;> simp [a, b] at top <;> omega
    · rintro (rfl|rfl) r <;> dsimp only [votes] <;> split_ifs <;> omega
  refine ⟨ranks, ?_, ?_, char,⟨?_, ?_⟩, ?_⟩
  · simp [votes, place]
  · rintro ⟨s, i⟩; cases s <;> simp [votes, place] <;> split_ifs <;> omega
  · exact ⟨k + 1, 0, le_rfl, by omega, (char _ _ le_rfl (by omega)).2 (Or.inl rfl), by omega⟩
  · rintro _ ⟨u, v, hu, hv, h, rfl⟩; rcases (char u v hu hv).1 h with h | h <;> omega
  · intro u v budget; rw [char u v (by omega) (by omega)]; omega

end MathlibExt.GameTheory.DistantCondorcetRepair
