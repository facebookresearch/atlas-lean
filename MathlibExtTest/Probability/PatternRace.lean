/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PatternRace
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Competing heads-and-tails patterns -/

noncomputable section
open ProbabilityTheory ProbabilityTheory.PatternRace MeasureTheory Finset
namespace MathlibExtTest.Probability.PatternRace

private abbrev A := [true, true, true]
private abbrev B := [false, true, true]
private abbrev race : Finset (List Bool) := {A, B}
private abbrev fair := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev biased := bernoulliMeasure true false ⟨2 / 3, by constructor <;> norm_num⟩

-- Stopping is absorbing: the second stream has both words but its first winner is THH.
example : stoppedWindow 3 race [true, true, true, false, true, true] = A ∧
    stoppedWindow 3 race [false, true, true, true] = B := by decide

private lemma fair_atom (b : Bool) : fair.real {b} = 1 / 2 := by
  cases b <;> norm_num [fair, bernoulliMeasure_real_apply]

private lemma biased_atom (b : Bool) : biased.real {b} = if b then 2 / 3 else 1 / 3 := by
  cases b <;> norm_num [biased, bernoulliMeasure_real_apply]

-- The four overlap entries are asymmetric: C(HHH,THH) = 0 but C(THH,HHH) = 6.
example : firstChance fair 3 race B = 7 / 8 ∧ meanWait fair 3 race = 7 := by
  have H := two_word_race fair (fun a ↦ by rw [fair_atom]; norm_num) A B (by decide) (by decide)
  simp only [fair_atom] at H
  norm_num [overlap, A, B, List.tails, List.cons_prefix_cons, List.reverse_cons] at H
  exact H

-- Now P(H) = 2/3: the same two targets give different odds and duration.
example : firstChance biased 3 race B = 19 / 27 ∧ meanWait biased 3 race = 19 / 4 := by
  have H := two_word_race biased (fun b ↦ by rw [biased_atom]; cases b <;> norm_num) A B
    (by decide) (by decide)
  simp only [biased_atom] at H
  norm_num [overlap, A, B, List.tails, List.cons_prefix_cons, List.reverse_cons] at H
  exact H

-- Waiting for HHH alone is longer: its three borders each contribute.
example : meanWait fair 3 {A} = 14 := by
  have ⟨_,hs,he⟩ := race_overlap_equations fair (L := 3) (fun b ↦ by rw [fair_atom]; norm_num)
    {A} (by simp) (by simp [A])
  specialize he A (by simp)
  simp only [sum_singleton] at hs he
  rw [hs,one_mul] at he; rw [he]
  norm_num [overlap, A, fair_atom, List.tails, List.cons_prefix_cons, List.reverse_cons]

private abbrev HH := [true, true]
private abbrev HT := [true, false]
private abbrev TH := [false, true]
private abbrev three : Finset (List Bool) := {HH, HT, TH}

-- The full overlap system, not three pairwise races: on fair flips the three outcomes have
-- probabilities 1/4, 1/4, 1/2 and the mean duration is 5/2.
example : firstChance fair 2 three HH = 1 / 4 ∧ firstChance fair 2 three HT = 1 / 4 ∧
    firstChance fair 2 three TH = 1 / 2 ∧ meanWait fair 2 three = 5 / 2 := by
  obtain ⟨_, hs, he⟩ := race_overlap_equations fair (L := 2)
    (fun b ↦ by rw [fair_atom]; norm_num) three (by decide) (by
      intro w hw; simp only [three, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> rfl)
  have h₁ := he HH (by decide)
  have h₂ := he HT (by decide)
  have h₃ := he TH (by decide)
  have h₄ : HH ∉ ({HT, TH} : Finset _) := by decide
  have h₅ : HT ∉ ({TH} : Finset _) := by decide
  simp only [three, sum_insert h₄, sum_insert h₅, sum_singleton, fair_atom] at hs h₁ h₂ h₃ ⊢
  norm_num [overlap, HH, HT, TH, List.tails, List.cons_prefix_cons, List.reverse_cons] at h₁ h₂ h₃
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end MathlibExtTest.Probability.PatternRace
