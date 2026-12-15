/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.MarkovDecisionProcessAdversary
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.Probabilistic.MarkovDecisionProcessWanted

/-! A two-state process. At state `0`, action `true` tosses a fair coin between `0` and `1`, and
action `false` stays at `0`; at state `1`, only `false` is enabled, and it stays at `1`. -/

private noncomputable def toss : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private noncomputable def coin : MDP (Fin 2) Bool Unit where
  initial := 0
  transition s a := if a then (if s = 0 then some toss else none) else some (PMF.pure s)
  label s := if s = 1 then {()} else ∅
  no_deadlocks s := ⟨false, PMF.pure s, rfl⟩

private theorem enabled_false (s : Fin 2) : Enabled coin s false := ⟨PMF.pure s, rfl⟩

private theorem enabled_toss : Enabled coin 0 true := ⟨toss, rfl⟩

private theorem weight_toss (t : Fin 2) : weight coin 0 true t = 2⁻¹ := rfl

private theorem weight_stay (s t : Fin 2) : weight coin s false t = if t = s then 1 else 0 := by
  simp [weight, coin, PMF.pure_apply]

-- A disabled action has weight zero everywhere.
example : ¬ Enabled coin 1 true ∧ ∀ t, weight coin 1 true t = 0 := by
  refine ⟨?_, fun t ↦ rfl⟩
  rintro ⟨p, hp⟩
  simp [coin] at hp

-- Legality rules out a disabled action and a step of probability zero.
example : ¬ Legal coin 1 [(true, 0)] ∧ ¬ Legal coin 0 [(false, 1)] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p, hp⟩ := h.1
    simp [coin] at hp
  · have h0 := h.2.1
    rw [weight_stay] at h0
    simp at h0

/-- Toss once from `0`, reaching `1`. -/
private def tossed : History coin :=
  ⟨(0, [(true, 1)]), enabled_toss, by rw [weight_toss]; norm_num, trivial⟩

/-- Toss once from `0`, reaching `1`, then stay at `1`. -/
private def tossedThenStayed : History coin :=
  ⟨(0, [(true, 1), (false, 1)]), enabled_toss, by rw [weight_toss]; norm_num,
    enabled_false 1, by rw [weight_stay]; norm_num, trivial⟩

/-- Stay at `0` once. -/
private def stayed : History coin :=
  ⟨(0, [(false, 0)]), enabled_false 0, by rw [weight_stay]; norm_num, trivial⟩

example : tossedThenStayed.origin = 0 ∧ tossedThenStayed.last = 1 ∧
    tossedThenStayed.length = 2 := ⟨rfl, rfl, rfl⟩

-- Prefixes keep the origin; the two-step history extends its one-step prefix, not the root.
example : (tossedThenStayed.prefix 1).val = tossed.val ∧
    (tossedThenStayed.prefix 0).val = (root coin 0).val ∧
    IsExtension tossed tossedThenStayed false 1 ∧
    ∀ a t, ¬ IsExtension (root coin 0) tossedThenStayed a t := by
  refine ⟨rfl, rfl, rfl, fun a t h ↦ ?_⟩
  simp [IsExtension, tossedThenStayed, root, History.origin] at h

/-- Toss at the one-state history of `0`, before any step, and stay at every other history. -/
private noncomputable def tossFirst : Adversary coin where
  actionLaw ρ := PMF.pure (decide (ρ.length = 0 ∧ ρ.last = 0))
  admissible ρ a ha := by
    rw [PMF.pure_apply] at ha
    split_ifs at ha with h
    · subst h
      cases hd : decide (ρ.length = 0 ∧ ρ.last = 0)
      · exact enabled_false _
      · rw [(decide_eq_true_iff.1 hd).2]
        exact enabled_toss
    · simp at ha

private noncomputable def fair : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- Choose each action with probability `1/2` at `0`, and stay at `1`. -/
private noncomputable def fairAtZero : Adversary coin where
  actionLaw ρ := if ρ.last = 0 then fair else PMF.pure false
  admissible ρ a ha := by
    by_cases h : ρ.last = 0
    · rw [h]
      cases a
      · exact enabled_false 0
      · exact enabled_toss
    · rw [ite_eq_right h, PMF.pure_apply] at ha
      split_ifs at ha with ha'
      · rw [ha']
        exact enabled_false _
      · simp at ha

private theorem fairAtZero_root : fairAtZero.actionLaw (root coin 0) = fair :=
  show (if (root coin 0).last = 0 then fair else PMF.pure false) = fair from ite_eq_left rfl

-- `tossFirst` is deterministic but not memoryless: `root coin 0` and `stayed` both end at `0`.
example : tossFirst.Deterministic ∧ ¬ tossFirst.Memoryless := by
  refine ⟨fun ρ ↦ ⟨_, rfl⟩, fun h ↦ ?_⟩
  have h' := congrArg (fun p : PMF Bool ↦ p true) (h (root coin 0) stayed rfl)
  simp [tossFirst, PMF.pure_apply, root, stayed, History.length, History.last,
    History.origin] at h'

-- `fairAtZero` is memoryless but not deterministic.
example : fairAtZero.Memoryless ∧ ¬ fairAtZero.Deterministic := by
  refine ⟨fun ρ η h ↦ by simp only [fairAtZero, h], fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := h (root coin 0)
  have h' := congrArg (fun p : PMF Bool ↦ p (!a)) (fairAtZero_root.symm.trans ha)
  simp [fair, PMF.ofFintype_apply, PMF.pure_apply] at h'

-- The probability of a history multiplies the action and transition probabilities of its steps.
private theorem probability_tossedThenStayed :
    tossedThenStayed.probability tossFirst = 2⁻¹ := by
  change ∏ i : Fin 2, _ = _
  rw [Fin.prod_univ_two]
  change PMF.pure true true * weight coin 0 true 1 *
    (PMF.pure false false * weight coin 1 false 1) = 2⁻¹
  simp [PMF.pure_apply, weight_toss, weight_stay]

/-- Toss once from `0`, reaching `1`, then stay at `1` forever. -/
private def tossThenStay : InfinitePath coin 0 where
  states n := if n = 0 then 0 else 1
  actions n := decide (n = 0)
  starts := rfl
  step_enabled n := by
    rcases n with _ | n
    · exact enabled_toss
    · exact enabled_false 1
  step_pos n := by
    rcases n with _ | n
    · simp [weight_toss]
    · simp [weight_stay]

example : tossThenStay.encode 0 = (none, 0) ∧ tossThenStay.encode 1 = (some true, 1) ∧
    tossThenStay.encode 2 = (some false, 1) := ⟨rfl, rfl, rfl⟩

example : tossThenStay ∈ cylinder 0 tossedThenStayed ∧ tossThenStay ∉ cylinder 0 stayed := by
  refine ⟨rfl, fun h ↦ ?_⟩
  have h' : (tossThenStay.trace 1).2 = [(false, 0)] := congrArg Prod.snd h
  simp [InfinitePath.trace, tossThenStay] at h'

/-! The theorem, applied to the process with the discrete σ-algebras. -/

private instance instMeasurableSpaceOptionBool : MeasurableSpace (Option Bool) := ⊤

-- The induced chain labels `tossed` as its last state `1`, moves from the root to `tossed` with
-- probability `1/2`, and never from the root to the two-step history; the decoded path law gives
-- the two-step history's cylinder probability `1/2`.
example : ∃ D : DTMC (History coin) Unit, D.label tossed = {()} ∧
    D.transition (root coin 0) tossed = 2⁻¹ ∧ D.transition (root coin 0) tossedThenStayed = 0 ∧
    ∃ μ : ∀ s, Measure (InfinitePath coin s), IsProbabilityMeasure (μ 0) ∧
      μ 0 (cylinder 0 tossedThenStayed) = 2⁻¹ := by
  obtain ⟨-, -, D, -, hlabel, hext, hnot, _decode, μ, hμ, -⟩ :=
    adversary_induced_chain_exists (Fin 2) Bool Unit coin tossFirst
  refine ⟨D, by rw [hlabel]; rfl, ?_, ?_, μ, (hμ 0).2.2.2.1, ?_⟩
  · rw [hext (root coin 0) tossed true 1 rfl]
    change PMF.pure true true * weight coin 0 true 1 = 2⁻¹
    simp [PMF.pure_apply, weight_toss]
  · refine hnot _ _ fun ⟨a, t, h⟩ ↦ ?_
    simp [IsExtension, tossedThenStayed, root, History.origin] at h
  · rw [(hμ 0).2.2.2.2 tossedThenStayed rfl, probability_tossedThenStayed]

-- For the memoryless `fairAtZero`, the finite chain moves from `(some false, 0)` to
-- `(some true, 1)` with probability `1/4`, and never into a state marked `none`.
example : ∃ F : DTMC (Option Bool × Fin 2) Unit,
    F.transition (some false, 0) (some true, 1) = 4⁻¹ ∧ F.transition (none, 0) (none, 1) = 0 := by
  obtain ⟨-, -, _D, -, -, -, -, _decode, _μ, -, hF⟩ :=
    adversary_induced_chain_exists (Fin 2) Bool Unit coin fairAtZero
  have hσ : fairAtZero.Memoryless := fun ρ η h ↦ by simp only [fairAtZero, h]
  obtain ⟨F, -, -, hstep, hnone, -⟩ := hF hσ
  refine ⟨F, ?_, hnone _ _ _⟩
  rw [hstep, weight_toss, fairAtZero_root]
  change (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

end Cslib.Probabilistic.MarkovDecisionProcessWanted
