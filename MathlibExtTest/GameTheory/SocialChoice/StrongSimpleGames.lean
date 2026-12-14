/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.StrongSimpleGames
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for strong simple games, information aggregation and social indeterminacy

The dictator game of a voter is a strong simple game whose social preference is the dictator's
order, so a constant sequence of dictator games leads to no complete social indeterminacy: a
cyclic tournament on three alternatives is never in the image. The majority game on three voters
is a strong simple game with `P_p = p ^ 3 + 3 p ^ 2 (1 - p)`, computed by `winProb_eq_sum`, so a
constant sequence of it has no asymptotically complete aggregation of information.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.StrongSimpleGames

open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.SocialIndeterminacy
open MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted (IsTournament)
open unitInterval Filter Topology

/-! ### Dictator games -/

open Classical in
/-- The dictator game of voter `d`: a coalition wins exactly when it contains `d`. -/
noncomputable def dictator {N : Type*} (d : N) : CoopGame N :=
  ⟨fun S => if d ∈ S then 1 else 0, by simp⟩

theorem isSimple_dictator {N : Type*} (d : N) : IsSimple (dictator d) := by
  refine ⟨fun S => ?_, by simp [dictator]⟩
  by_cases h : d ∈ S <;> simp [dictator, h]

theorem isStrong_dictator {N : Type*} (d : N) : IsStrong (dictator d) := by
  intro S
  by_cases h : d ∈ S <;> simp [dictator, h]

/-- The social preference of a dictator game is the dictator's order. -/
theorem socialPreference_dictator {N A : Type*} (d : N) (R : Profile A N) :
    socialPreference (dictator d) R = (R d).lt := by
  funext a b
  by_cases h : (R d).lt a b <;> simp [socialPreference, IsWinning, dictator, h]

/-- The cyclic tournament `0 → 1 → 2 → 0` on three alternatives. -/
def cycle3 (a b : Fin 3) : Prop := b = a + 1

instance : DecidableRel cycle3 := fun a b => inferInstanceAs (Decidable (b = a + 1))

theorem isTournament_cycle3 : IsTournament (⟨cycle3⟩ : Digraph (Fin 3)) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩ <;> dsimp only <;> unfold cycle3 <;> revert a <;>
    try revert b
  all_goals decide

/-- A dictator game never attains the cyclic tournament, as the dictator's order is transitive. -/
theorem cycle3_notMem_socialWelfareImage_dictator {N : Type*} (d : N) :
    cycle3 ∉ socialWelfareImage (dictator d) (Fin 3) := by
  rintro ⟨R, hR⟩
  rw [socialPreference_dictator] at hR
  have h01 : (R d).lt 0 1 := by rw [hR]; decide
  have h12 : (R d).lt 1 2 := by rw [hR]; decide
  have h20 : (R d).lt 2 0 := by rw [hR]; decide
  exact (R d).irrefl 0 ((R d).trans ((R d).trans h01 h12) h20)

/-- A constant sequence of dictator games does not lead to complete social indeterminacy. -/
theorem not_leadsToCompleteSocialIndeterminacy_dictator {N : Type*} (d : N) :
    ¬ LeadsToCompleteSocialIndeterminacy (fun _ : ℕ => dictator d) := by
  intro h
  obtain ⟨k₀, hk⟩ := h (Fin 3) cycle3 isTournament_cycle3
  exact cycle3_notMem_socialWelfareImage_dictator d (hk k₀ le_rfl)

/-! ### Majority on three voters -/

/-- The majority game on three voters: a coalition wins exactly when it has at least two
voters. -/
noncomputable def majority3 : CoopGame (Fin 3) :=
  ⟨fun S => if 2 ≤ S.ncard then 1 else 0, by simp⟩

theorem isSimple_majority3 : IsSimple majority3 := by
  refine ⟨fun S => ?_, ?_⟩
  · by_cases h : 2 ≤ S.ncard <;> simp [majority3, h]
  · simp [majority3, Set.ncard_univ]

theorem isStrong_majority3 : IsStrong majority3 := by
  intro S
  have h := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  by_cases h1 : 2 ≤ S.ncard <;> by_cases h2 : 2 ≤ Sᶜ.ncard <;> simp [majority3, h1, h2] <;>
    omega

/-- The social preference of the majority game on three voters is a tournament. -/
example (A : Type*) (R : Profile A (Fin 3)) :
    IsTournament (⟨socialPreference majority3 R⟩ : Digraph A) :=
  isTournament_socialPreference isSimple_majority3 isStrong_majority3 R

/-- `P_p` of the majority game on three voters, by `winProb_eq_sum`. -/
theorem winProb_majority3 (p : I) :
    winProb majority3 p = (p : ℝ) ^ 3 + 3 * (p : ℝ) ^ 2 * (1 - p) := by
  rw [winProb_eq_sum _ isSimple_majority3.zeroOne]
  have : ∀ S : Finset (Fin 3), majority3.charFun S = if 2 ≤ S.card then 1 else 0 := by
    intro S
    simp [majority3, Set.ncard_coe_finset]
  simp only [this]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (f := fun m => (p : ℝ) ^ m * (1 - p : ℝ) ^ (Fintype.card (Fin 3) - m) *
      (if 2 ≤ m then 1 else 0))]
  simp [Finset.sum_range_succ]
  ring

/-- A constant sequence of the majority game on three voters has no asymptotically complete
aggregation of information: `P_{3/4} = 27/32`. -/
theorem not_hasAsymptoticallyCompleteAggregation_majority3 :
    ¬ HasAsymptoticallyCompleteAggregation (fun _ : ℕ => majority3) := by
  intro h
  have hp : (1 / 2 : ℝ) < ((⟨3 / 4, by norm_num, by norm_num⟩ : I) : ℝ) := by norm_num
  have := tendsto_nhds_unique (h _ hp) tendsto_const_nhds
  rw [winProb_majority3] at this
  norm_num at this

end MathlibExtTest.GameTheory.SocialChoice.StrongSimpleGames
