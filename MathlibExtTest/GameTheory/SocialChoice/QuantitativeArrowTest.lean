/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.QuantitativeArrow
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace MathlibExt.GameTheory.SocialChoice.QuantitativeArrow

private def dictator : Constitution 3 3 := fun x p => rankingOutcome (x 0) p

private theorem dictator_iia : IndependentOfIrrelevantAlternatives dictator :=
  fun _ _ _ h => h 0

private theorem dictator_transitive : TransitiveConstitution dictator :=
  fun x => ⟨x 0, rfl⟩

example (μ : Ranking 3 → ℝ) : paradoxProbability μ dictator = 0 := by
  classical
  have h (x : Profile 3 3) : TransitiveOutcome (dictator x) := dictator_transitive x
  simp [paradoxProbability, profileProbability, h]

example (μ : Ranking 3 → ℝ) : constitutionDistance μ dictator dictator = 0 := by
  classical
  simp [constitutionDistance, profileProbability]

private def pickFirst : ArrowWanted.SocialWelfareFunction (Fin 3) (Fin 3) := fun x => x 0

example : ArrowWanted.IsIIA pickFirst :=
  fun _ _ _ _ h => h 0

example : (transitiveConstitutionEquivSocialWelfareFunction 3 3).symm pickFirst =
    ⟨dictator, dictator_transitive⟩ := by
  apply Subtype.ext
  funext x p
  apply Bool.eq_iff_iff.mpr
  change ((transitiveConstitutionEquivSocialWelfareFunction 3 3).symm
    pickFirst).1 x p = true ↔ rankingOutcome (x 0) p = true
  simp [pickFirst, rankingOutcome, rankingEquivStrictTotalOrder_apply_lt_iff]

example (x : ArrowWanted.Profile (Fin 3) (Fin 3)) (p : AlternativePair 3) :
    (transitiveConstitutionEquivSocialWelfareFunction 3 3 ⟨dictator, dictator_transitive⟩ x).lt
      p.val.1 p.val.2 ↔ (x 0).lt p.val.1 p.val.2 := by
  simp [dictator, rankingOutcome, rankingEquivStrictTotalOrder_symm_apply_lt_iff]

example :
    ArrowWanted.IsIIA
      (transitiveConstitutionEquivSocialWelfareFunction 3 3 ⟨dictator, dictator_transitive⟩) :=
  (independentOfIrrelevantAlternatives_iff_isIIA ⟨dictator, dictator_transitive⟩).mp dictator_iia

private def rotation : Ranking 3 := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def cyclicProfile : Profile 3 3 :=
  fun i => if i = 0 then Equiv.refl _ else if i = 1 then rotation else rotation.symm

private def majority : Constitution 3 3 := fun x p =>
  (rankingOutcome (x 0) p && rankingOutcome (x 1) p) ||
  (rankingOutcome (x 1) p && rankingOutcome (x 2) p) ||
  (rankingOutcome (x 2) p && rankingOutcome (x 0) p)

example : IndependentOfIrrelevantAlternatives majority := by
  intro p x y h
  simp only [majority, h 0, h 1, h 2]

private theorem cyclicProfile_paradox : ¬ TransitiveOutcome (majority cyclicProfile) := by
  rintro ⟨r, hr⟩
  let p01 : AlternativePair 3 := ⟨(0, 1), by decide⟩
  let p12 : AlternativePair 3 := ⟨(1, 2), by decide⟩
  let p02 : AlternativePair 3 := ⟨(0, 2), by decide⟩
  have h01 : majority cyclicProfile p01 = true := by decide
  have h12 : majority cyclicProfile p12 = true := by decide
  have h02 : majority cyclicProfile p02 = false := by decide
  rw [hr] at h01 h12 h02
  have ha : r 0 < r 1 := of_decide_eq_true h01
  have hb : r 1 < r 2 := of_decide_eq_true h12
  exact of_decide_eq_false h02 (ha.trans hb)

example : 0 < paradoxProbability (fun _ : Ranking 3 => (1 : ℝ) / 6) majority := by
  classical
  unfold paradoxProbability profileProbability
  apply Finset.sum_pos'
  case h =>
    intro x _
    split
    · exact Finset.prod_nonneg (fun _ _ => by norm_num)
    · exact le_rfl
  case hs =>
    refine ⟨cyclicProfile, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left cyclicProfile_paradox]
    exact Finset.prod_pos (fun _ _ => by norm_num)

private noncomputable def uniformLaw : Ranking 3 → ℝ := fun _ => 1 / 6

example (r : Ranking 3) (p : AlternativePair 3) :
    rankingOutcome (reverseRanking r) p = !(rankingOutcome r p) :=
  rankingOutcome_reverseRanking r p

example (r : Ranking 3) : reverseRanking (reverseRanking r) = r :=
  reverseRanking_involutive r

example : profileProbability (n := 3) uniformLaw (fun x => dictator x ≠ dictator x) =
    profileProbability (n := 3) uniformLaw (fun _ => False) :=
  profileProbability_congr uniformLaw (fun _ => ⟨fun h => h rfl, False.elim⟩)

private theorem uniformLaw_approximation (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∃ W : ArrowWanted.SocialWelfareFunction (Fin 3) (Fin 3),
      ArrowWanted.IsIIA W ∧
      constitutionDistance uniformLaw dictator
        ((transitiveConstitutionEquivSocialWelfareFunction 3 3).symm W).1 < 9 * ε ∧
      (ArrowWanted.IsPareto W → ArrowWanted.IsDictatorial W) := by
  obtain ⟨C, _, h⟩ := exists_isIIA_constitutionDistance_lt (1 / 6) (by norm_num)
  have hs : (∑ r : Ranking 3, uniformLaw r) = 1 := by
    norm_num [uniformLaw, Fintype.card_perm, Nat.factorial]
  have hp : paradoxProbability uniformLaw dictator <
      Real.exp (-C / ((1 / 6) * ε ^ (3 + 1 / (2 * (1 / 6 : ℝ) ^ 2)))) := by
    have ht (x : Profile 3 3) : TransitiveOutcome (dictator x) := dictator_transitive x
    have hz : paradoxProbability uniformLaw dictator = 0 := by
      simp [paradoxProbability, profileProbability, ht]
    rw [hz]
    exact Real.exp_pos _
  obtain ⟨W, hW, hd, hArrow⟩ := h 3 (by decide) uniformLaw (1 / 6)
    (fun _ => by norm_num [uniformLaw]) hs (fun _ => rfl) (by norm_num)
    (fun _ => le_rfl) ⟨Equiv.refl _, rfl⟩ (by norm_num [Nat.factorial])
    ε hε hε' 3 (by decide) dictator dictator_iia hp
  exact ⟨W, hW, by norm_num at hd ⊢; exact hd, hArrow (by decide)⟩

end MathlibExt.GameTheory.SocialChoice.QuantitativeArrow
