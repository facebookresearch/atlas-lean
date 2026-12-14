/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! # Priority tie refinements preserving a hospital assignment -/

@[expose] public section
namespace MathlibExt.GameTheory.HospitalTieStability

open Finset

/-- **No challenger precedes an incumbent in a priority tie.** At the lowest occupied
priority of a full hospital, keep the assigned residents and those outsiders who strictly
prefer this hospital to their current assignment. After discarding irrelevant outsiders,
the tied group has $n$ positions, best first from zero. Its incumbent ranks form $S$.
A blocking pair occurs within this tie exactly when a challenger has an earlier rank
than some incumbent. Strictly higher-priority challengers are checked separately.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, asks about hospital
capacities and stable assignment. This tie-refinement test is defined here. -/
def Clear (n : ℕ) (S : Finset ℕ) := ∀ i ∈ S, ∀ j<n, j ∉ S → i<j

private theorem firstRanks {a n : ℕ} (S : Finset ℕ) (sub : S ⊆ range n) (size : S.card = a) :
    Clear n S ↔ S=range a := by
  constructor
  · intro ok; apply eq_of_subset_of_card_le _ (by simp [size])
    intro i hi; by_contra miss; have ai : a ≤ i := le_of_not_gt fun e => miss (mem_range.mpr e)
    have h : range a ⊆ S := by
      intro j jm; by_contra out; have jl := mem_range.mp jm
      have bad := ok i hi j (jl.trans_le (ai.trans (mem_range.mp (sub hi)).le)) out; omega
    have same := eq_of_subset_of_card_le h (by simp [size]); rw [← same] at hi; exact miss hi
  · rintro rfl i hi j _ out; simp only [mem_range, not_lt] at hi out; omega

/-- **Exact stability probability after independent priority refinements.** Fix a full
assignment with strict applicant preferences. At each hospital $h$ its lowest occupied
priority tie has $a_h$ incumbents and $b_h$ interested outsiders. Record separately whether
any strictly higher-priority outsider prefers a move there. In a uniform tie order, the
incumbent ranks among these $a_h+b_h$ relevant people form a uniform $a_h$-subset. If
there is any strict challenger, no refinement is stable. Otherwise exactly one global
incumbent-rank placement is stable: every such tie has all its incumbents first. For
independent uniform refinements the stability probability is therefore the reciprocal of
$\prod_h\binom{a_h+b_h}{a_h}$. This counts rank placements; identities within either side
of a tie can still be permuted. It includes ties with no interested outsiders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, concerns hospital
assignments. The stable rank placements are counted here. With no strict challenger, the
stable fraction is the reciprocal of the number of placements. -/
theorem refinements {H : Type*} [Fintype H] [DecidableEq H] (a b : H → ℕ) (bad : H → Bool) :
    let choices := fun h => (range (a h + b h)).powersetCard (a h)
    let Ω := Fintype.piFinset choices
    let valid := fun (s : H → Finset ℕ) => ∀ h, bad h=false ∧ Clear (a h + b h) (s h)
    let good := Ω.filter (fun s => decide (∀ h, bad h=false ∧
      ∀ i ∈ s h, ∀ j ∈ range (a h + b h), j ∉ s h → i<j))
    (∀ s ∈ Ω, valid s ↔ (∀ h, bad h=false) ∧ s=fun h => range (a h)) ∧
      Ω.card=(∏ h, (a h + b h).choose (a h)) ∧
      good.card=(if ∀ h, bad h=false then 1 else 0) ∧
      ((∀ h, bad h=false) → ((good.card : ℝ) / Ω.card)=
        (∏ h, ((a h + b h).choose (a h) : ℝ))⁻¹) := by
  classical
  intro choices Ω valid good
  have classify (s) (mem : s ∈ Ω) : valid s ↔ (∀ h, bad h=false) ∧ s=fun h => range (a h) := by
    have fits := Fintype.mem_piFinset.mp mem
    constructor
    · intro stable; refine ⟨fun h => (stable h).1, ?_⟩; funext h
      obtain ⟨sub, size⟩ := mem_powersetCard.mp (fits h)
      exact (firstRanks _ sub size).1 (stable h).2
    · rintro ⟨none, rfl⟩ h
      exact ⟨none h, (firstRanks _ (range_mono (by omega)) (card_range _)).2 rfl⟩
  have total : Ω.card=∏ h, (a h + b h).choose (a h) := by
    dsimp [Ω]; rw [Fintype.card_piFinset]; simp [choices, card_powersetCard]
  have clean (s) : s ∈ good ↔ s ∈ Ω ∧ valid s := by simp [good, valid, Clear]
  have target : (fun h => range (a h)) ∈ Ω := by
    apply Fintype.mem_piFinset.mpr; intro h; apply mem_powersetCard.mpr
    exact ⟨range_mono (by omega), card_range _⟩
  have cnt : good.card=(if ∀ h, bad h=false then 1 else 0) := by
    split_ifs with none
    · have eq : good={fun h => range (a h)} := by
        ext s; rw [clean, mem_singleton]; constructor
        · rintro ⟨inO, w⟩; exact ((classify _ inO).1 w).2
        · rintro rfl; exact ⟨target, (classify _ target).2 ⟨none, rfl⟩⟩
      rw [eq, card_singleton]
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro s h
      obtain ⟨inO, w⟩ := (clean s).1 h; exact none ((classify _ inO).1 w).1
  refine ⟨classify, total, cnt, ?_⟩
  intro none; rw [cnt, ite_eq_left none, total]; simp

end MathlibExt.GameTheory.HospitalTieStability
