/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Online.MatchingLowerBound
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# RANKING for online bipartite matching

RANKING samples a single permutation of the offline vertices before any arrivals. Conditioned on
that permutation, it is a deterministic online matcher: the available neighbor of least rank is
chosen, independently of the order in which the current neighbor list is presented. The same ranks
are used throughout the run. This is not the algorithm that draws a fresh neighbor at each step.

## References

* R. M. Karp, U. V. Vazirani, V. V. Vazirani, *An optimal algorithm for on-line bipartite
  matching*, STOC 1990, §1, “The Ranking Algorithm”.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.Ranking

open MatchingLowerBound
open scoped ENNReal

variable {n : ℕ}

/-- Ranks of the currently unmatched offline neighbors. -/
def availableRanks (rank : Equiv.Perm (Fin n)) (used neighbors : List (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ rank.symm i ∈ neighbors ∧ rank.symm i ∉ used

/-- The free neighbor of lowest numerical rank, or `none` if there is no free neighbor. `rank`
maps an offline vertex to its position in the priority order. -/
def pick (rank : Equiv.Perm (Fin n)) (used neighbors : List (Fin n)) : Option (Fin n) :=
  let s := availableRanks rank used neighbors
  if h : s.Nonempty then some (rank.symm (s.min' h)) else none

/-- RANKING proposes exactly the eligible neighbor whose rank is no larger than that of any
other eligible neighbor. Repeated occurrences or reordering of the neighbors do not matter. -/
theorem pick_eq_some_iff (rank : Equiv.Perm (Fin n)) (used neighbors : List (Fin n)) (v : Fin n) :
    pick rank used neighbors = some v ↔ v ∈ neighbors ∧ v ∉ used ∧
      ∀ w ∈ neighbors, w ∉ used → rank v ≤ rank w := by
  by_cases h : (availableRanks rank used neighbors).Nonempty
  · simp only [pick, dite_eq_left h, Option.some.injEq, Equiv.symm_apply_eq, Finset.min'_eq_iff]
    constructor
    · rintro ⟨hm, least⟩
      have hv : v ∈ neighbors ∧ v ∉ used := by simpa [availableRanks] using hm
      exact ⟨hv.1, hv.2, fun w hw hu ↦ least (rank w) (by simp [availableRanks, hw, hu])⟩
    · rintro ⟨hv, hu, least⟩
      refine ⟨by simp [availableRanks, hv, hu], ?_⟩
      intro j hj
      have hw : rank.symm j ∈ neighbors ∧ rank.symm j ∉ used := by
        simpa [availableRanks] using hj
      simpa using least (rank.symm j) hw.1 hw.2
  · simp only [pick, dite_eq_right h, reduceCtorEq, false_iff, not_and]
    intro hv hu _
    exact h ⟨rank v, by simp [availableRanks, hv, hu]⟩

/-- Vertices already used after the given arrival history with this fixed rank order. -/
def usedAfter (rank : Equiv.Perm (Fin n)) (history : List (List (Fin n))) : List (Fin n) :=
  history.foldl (fun used neighbors ↦ match pick rank used neighbors with
    | some v => v :: used
    | none => used) []

/-- The deterministic online matcher for one fixed priority order. -/
def matcher (rank : Equiv.Perm (Fin n)) : OnlineMatcher n :=
  ⟨fun history neighbors ↦ pick rank (usedAfter rank history) neighbors⟩

/-- The law of the initial draw: each permutation of the `n` offline vertices has mass `1/n!`,
including the unique empty permutation when `n = 0`. -/
noncomputable def rankLaw (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun _ ↦ (n.factorial : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero n)
      (ENNReal.natCast_ne_top _))

/-- The mass of each priority order before the first arrival. -/
theorem rankLaw_apply (rank : Equiv.Perm (Fin n)) :
    rankLaw n rank = (n.factorial : ℝ≥0∞)⁻¹ := rfl

/-- **RANKING** as a probability distribution on deterministic online matchers, obtained by
sampling a uniform permutation once and using its matcher for the entire history. -/
noncomputable def ranking (n : ℕ) : PMF (OnlineMatcher n) := (rankLaw n).map matcher

end Cslib.Algorithms.Lean.Online.Ranking
