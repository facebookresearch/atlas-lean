/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyLattice
public import MathlibExt.GameTheory.Matching.ProposerOptimal
public import MathlibExt.GameTheory.Matching.StableMechanism

/-! # Week 4 exercises: which side proposes, and truncation

The market: applicants `A = 0`, `B = 1`, programs `x = 0`, `y = 1`, with `A : x, y`, `B : y, x`,
`x : B, A`, `y : A, B`. A ranking maps a position to a partner.

* 4.1: both orientations of the deferred-acceptance algorithm, their proposal counts and the
  final value of the measure `remaining`.
* 4.2: the two perfect matchings are the only ones and both are stable; the applicant-proposing
  outcome is the top of the lattice of stable matchings and the program-proposing one its bottom.
* 4.3 with complete lists: each program's only other complete report leaves the
  applicant-proposing outcome unchanged.
* 4.3 with truncation, in the model with outside options: if `x` declares `A` unacceptable, the
  market has a unique stable matching, the crossed one, so the proposal matching
  (`RuralHospitals.proposalMatching`, the applicant-proposing outcome) gives `x` its true favorite
  `B`, while under truthful complete reports it gives the straight matching and `x` gets `A`. The
  truncated report is not a complete list; no full-list manipulation is claimed.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises

open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable)
open MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
open MathlibExt.GameTheory.Matching.RuralHospitals (IsStableSingle proposalMatching
  isStableSingle_proposalMatching proposalMatching_proposer_optimal IsCompleteList)
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

/-! ## Complete lists -/

abbrev straight : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
abbrev crossed : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Applicants' rankings: `A : x, y`, `B : y, x`. -/
def applicants : Fin 2 → Equiv.Perm (Fin 2) := ![straight, crossed]

/-- Programs' rankings: `x : B, A`, `y : A, B`. -/
def programs : Fin 2 → Equiv.Perm (Fin 2) := ![crossed, straight]

/-- **4.1, applicants propose**: two proposals, the straight matching. -/
theorem applicant_proposing : gsMatching applicants programs = straight := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, gsMatching applicants programs i = straight i)

/-- **4.1, programs propose**: read applicant by applicant, the crossed matching. -/
theorem program_proposing : (gsMatching programs applicants).symm = crossed := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, (gsMatching programs applicants).symm i = crossed i)

/-- **4.1, proposal counts**: two proposals in each orientation. -/
theorem proposal_counts :
    ∑ m : Fin 2, (galeShapley applicants programs).next[m] = 2 ∧
      ∑ m : Fin 2, (galeShapley programs applicants).next[m] = 2 := by
  decide +kernel

/-- **4.1, the measure**: `remaining` starts at `n² = 4` and ends at `2` in each orientation. -/
theorem remaining_values :
    remaining (init 2) = 4 ∧ remaining (galeShapley applicants programs) = 2 ∧
      remaining (galeShapley programs applicants) = 2 := by
  decide +kernel

/-- Every permutation of two elements is the identity or the swap. -/
theorem perm_two_cases (μ : Equiv.Perm (Fin 2)) : μ = straight ∨ μ = crossed := by
  have h01 : μ 0 ≠ μ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (μ.injective h)
  have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases key (μ 0) (μ 1) h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    apply Equiv.ext
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  · right
    apply Equiv.ext
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1

theorem isStable_iff_ranks (μ : Equiv.Perm (Fin 2)) :
    IsStable (mprefs applicants) (wprefs programs) μ ↔ ∀ m w : Fin 2,
      ¬ ((applicants m).symm w < (applicants m).symm (μ m) ∧
        (programs w).symm m < (programs w).symm (μ.symm w)) :=
  Iff.rfl

theorem isStable_straight : IsStable (mprefs applicants) (wprefs programs) straight :=
  (isStable_iff_ranks _).2 (by decide +kernel)

theorem isStable_crossed : IsStable (mprefs applicants) (wprefs programs) crossed :=
  (isStable_iff_ranks _).2 (by decide +kernel)

/-- **4.2**: the stable matchings are exactly the straight and the crossed matching. -/
theorem isStable_iff (μ : Equiv.Perm (Fin 2)) :
    IsStable (mprefs applicants) (wprefs programs) μ ↔ μ = straight ∨ μ = crossed := by
  refine ⟨fun _ => perm_two_cases μ, ?_⟩
  rintro (rfl | rfl)
  · exact isStable_straight
  · exact isStable_crossed

/-- **4.2, the two ends**: the applicant-proposing outcome is the top of the lattice of stable
matchings (every applicant weakly prefers it) and the program-proposing one its bottom. -/
theorem top_and_bottom :
    (⊤ : StableMatching (mprefs applicants) (wprefs programs)).matching = straight ∧
      (⊥ : StableMatching (mprefs applicants) (wprefs programs)).matching = crossed := by
  rw [top_eq_gsMatching, bot_eq_gsMatching_symm]
  exact ⟨applicant_proposing, program_proposing⟩

/-- **4.2**: the two stable matchings differ, so applicants strictly prefer the top. -/
theorem applicants_strictly_prefer_straight (m : Fin 2) :
    (mprefs applicants m).lt (straight m) (crossed m) := by
  revert m
  change ∀ m : Fin 2, (applicants m).symm (straight m) < (applicants m).symm (crossed m)
  decide +kernel

/-- **4.3, complete lists**: whichever complete ranking program `x` reports, applicant-proposing
deferred acceptance returns the straight matching, so `x` keeps `A`. -/
theorem report_x_complete (σ : Equiv.Perm (Fin 2)) :
    gsMatching applicants (Function.update programs 0 σ) = straight := by
  apply Equiv.ext
  rcases perm_two_cases σ with rfl | rfl
  · exact (by decide +kernel : ∀ i,
      gsMatching applicants (Function.update programs 0 straight) i = straight i)
  · exact (by decide +kernel : ∀ i,
      gsMatching applicants (Function.update programs 0 crossed) i = straight i)

/-- **4.3, complete lists**: whichever complete ranking program `y` reports, the outcome is the
straight matching: `y` holds `B` under either report, so no complete report of `y` helps. -/
theorem report_y_complete (σ : Equiv.Perm (Fin 2)) :
    gsMatching applicants (Function.update programs 1 σ) = straight := by
  apply Equiv.ext
  rcases perm_two_cases σ with rfl | rfl
  · exact (by decide +kernel : ∀ i,
      gsMatching applicants (Function.update programs 1 straight) i = straight i)
  · exact (by decide +kernel : ∀ i,
      gsMatching applicants (Function.update programs 1 crossed) i = straight i)

/-! ## Truncation, with outside options -/

/-- Rank of a partner or of remaining single (`none`); smaller is better. -/
def optRank (r : Fin 2 → ℕ) (single : ℕ) : Option (Fin 2) → ℕ := fun o => o.elim single r

/-- Applicants' ranks: `A : x, y, ∅`, `B : y, x, ∅`. -/
def appRank : Fin 2 → Option (Fin 2) → ℕ := ![optRank ![0, 1] 2, optRank ![1, 0] 2]

/-- Programs' true ranks: `x : B, A, ∅`, `y : A, B, ∅`. -/
def progRank : Fin 2 → Option (Fin 2) → ℕ := ![optRank ![1, 0] 2, optRank ![0, 1] 2]

/-- Programs' ranks when `x` truncates to `B, ∅, A` (declares `A` unacceptable). -/
def progRankTrunc : Fin 2 → Option (Fin 2) → ℕ := ![optRank ![2, 0] 1, optRank ![0, 1] 2]

def appPrefs : Fin 2 → MathlibExt.Order.StrictTotalOrder (Option (Fin 2)) :=
  fun m => rankOrder (appRank m) (by revert m; decide)

def progPrefs : Fin 2 → MathlibExt.Order.StrictTotalOrder (Option (Fin 2)) :=
  fun w => rankOrder (progRank w) (by revert w; decide)

def progPrefsTrunc : Fin 2 → MathlibExt.Order.StrictTotalOrder (Option (Fin 2)) :=
  fun w => rankOrder (progRankTrunc w) (by revert w; decide)

instance (m : Fin 2) : DecidableRel (appPrefs m).lt :=
  fun a b => inferInstanceAs (Decidable (appRank m a < appRank m b))

instance (w : Fin 2) : DecidableRel (progPrefs w).lt :=
  fun a b => inferInstanceAs (Decidable (progRank w a < progRank w b))

instance (w : Fin 2) : DecidableRel (progPrefsTrunc w).lt :=
  fun a b => inferInstanceAs (Decidable (progRankTrunc w a < progRankTrunc w b))

/-- The truncated report of `x` is not a complete list: `A` is unacceptable. -/
theorem trunc_not_complete : ¬ IsCompleteList (progPrefsTrunc 0) :=
  fun h => (by decide : ¬ (progPrefsTrunc 0).lt (some 0) none) (h 0)

/-- The true list of `x` is complete. -/
theorem true_complete : IsCompleteList (progPrefs 0) := by
  intro a
  revert a
  change ∀ a : Fin 2, progRank 0 (some a) < progRank 0 none
  decide

/-- **The truncated market has exactly one stable matching**, the crossed one, read on all
partial matchings (`f` the applicants' partners, `g` the programs' partners). -/
theorem trunc_unique_fun : ∀ f g : Fin 2 → Option (Fin 2),
    (∀ m w, g w = some m ↔ f m = some w) →
    (∀ m, ¬ (appPrefs m).lt none (f m)) → (∀ w, ¬ (progPrefsTrunc w).lt none (g w)) →
    (∀ m w, ¬ ((appPrefs m).lt (some w) (f m) ∧ (progPrefsTrunc w).lt (some m) (g w))) →
    ∀ m, f m = crossed.toPEquiv m := by
  decide +kernel

theorem trunc_unique {μ : Fin 2 ≃. Fin 2} (hμ : IsStableSingle appPrefs progPrefsTrunc μ) :
    μ = crossed.toPEquiv := by
  obtain ⟨h₁, h₂, h₃⟩ := hμ
  exact PEquiv.ext (trunc_unique_fun μ μ.symm (fun _ _ => PEquiv.eq_some_iff μ) h₁ h₂ h₃)

/-- **4.3, truncation**: the applicant-proposing outcome after `x` truncates is the crossed
matching. -/
theorem proposalMatching_trunc : proposalMatching appPrefs progPrefsTrunc = crossed.toPEquiv :=
  trunc_unique (isStableSingle_proposalMatching appPrefs progPrefsTrunc)

theorem isStableSingle_straight : IsStableSingle appPrefs progPrefs straight.toPEquiv := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Only the straight matching gives each applicant a partner at least as good as his first
choice. -/
theorem straight_of_not_lt_fun : ∀ f : Fin 2 → Option (Fin 2),
    (∀ m, ¬ (appPrefs m).lt (straight.toPEquiv m) (f m)) → ∀ m, f m = straight.toPEquiv m := by
  decide +kernel

/-- **4.3, truthful reports**: the applicant-proposing outcome is the straight matching. -/
theorem proposalMatching_true : proposalMatching appPrefs progPrefs = straight.toPEquiv :=
  PEquiv.ext (straight_of_not_lt_fun _ fun m =>
    proposalMatching_proposer_optimal isStableSingle_straight m)

/-- **4.3, who gains**: truthfully `x` is matched with `A`; after truncating, with `B`, whom it
truly prefers. -/
theorem x_gains_by_truncation :
    (proposalMatching appPrefs progPrefs).symm 0 = some 0 ∧
      (proposalMatching appPrefs progPrefsTrunc).symm 0 = some 1 ∧
      (progPrefs 0).lt (some 1) (some 0) := by
  rw [proposalMatching_true, proposalMatching_trunc]
  decide +kernel

#print axioms applicant_proposing
#print axioms program_proposing
#print axioms isStable_iff
#print axioms top_and_bottom
#print axioms report_x_complete
#print axioms proposalMatching_trunc
#print axioms proposalMatching_true
#print axioms x_gains_by_truncation

end CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises
