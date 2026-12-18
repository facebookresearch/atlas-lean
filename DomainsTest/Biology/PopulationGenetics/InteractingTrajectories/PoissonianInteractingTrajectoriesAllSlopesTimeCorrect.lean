/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.InteractingTrajectories.PoissonianInteractingTrajectoriesAllSlopesTimeCorrect
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Slope walk checks

Use the two-birth non-degenerate example to check both the declared cost and the slope
specification. The pointwise checks include the second trajectory before birth, at birth,
and at a resident switch, and the initial trajectory after extinction. Direct walk checks cover
extinction before a later switch and both outcomes in the final residency.
-/

open Domains.Biology.PopulationGenetics.InteractingTrajectories
open WantedExt.Biology.PoissonianInteractingTrajectoriesWanted
open Cslib.Algorithms.Lean TimeM

private noncomputable def births : List (ℝ × ℝ) := [(0, 1), (3 / 4, 2)]

private theorem ordered_births : IsOrderedInput births.length (inT births) (inA births) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [inT, births, List.getD]
  · intro i j hi hij hj
    change j ≤ 2 at hj
    have h1 : i = 1 := by omega
    have h2 : j = 2 := by omega
    subst i j
    norm_num [inT, births, List.getD]
  · intro i hi hn
    change i ≤ 2 at hn
    interval_cases i <;> norm_num [inA, births, List.getD]

private theorem birth_times {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ 2) :
    inT births i = exampleT 2 i := by
  interval_cases i <;> norm_num [inT, births, List.getD, exampleT]

private theorem birth_slopes {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ 2) :
    inA births i = exampleA i := by
  interval_cases i <;> norm_num [inA, births, List.getD, exampleA]

private theorem states_agree (j : ℕ) :
    state 2 (inT births) (inA births) j = state 2 (exampleT 2) exampleA j := by
  induction j with
  | zero => simp only [state_zero]
  | succ j ih =>
    rw [state_succ, state_succ, ih]
    let S := state 2 (exampleT 2) exampleA j
    have hc : candidates 2 (inT births) S = candidates 2 (exampleT 2) S := by
      by_cases h : S.born < 2
      · simp [candidates, h, birth_times (i := S.born + 1) (by omega) (by omega)]
      · simp [candidates, h]
    have hb (s : ℝ) : IsBirthAt 2 (inT births) S s = IsBirthAt 2 (exampleT 2) S s := by
      by_cases h : S.born < 2
      · simp [IsBirthAt, h, birth_times (i := S.born + 1) (by omega) (by omega)]
      · simp [IsBirthAt, h]
    have hn : nextTime 2 (inT births) S = nextTime 2 (exampleT 2) S := by
      simp only [nextTime, hc]
    change advance 2 (inT births) (inA births) S = advance 2 (exampleT 2) exampleA S
    rw [advance, advance, hn]
    split
    · rename_i s _
      simp only [step, hb s]
      congr 1
      funext i
      by_cases h : IsBirthAt 2 (exampleT 2) S s ∧ i = S.born + 1
      · simp only [ite_eq_left h]
        exact birth_slopes (by omega) (by have := h.1.1; omega)
      · simp only [ite_eq_right h]
    · rfl

private theorem nondegenerate_births : ¬IsDegenerate births.length (inT births) (inA births) := by
  have hh : height 2 (inT births) (inA births) = height 2 (exampleT 2) exampleA := by
    funext i s
    simp only [height, stateIndex, states_agree]
  have hc : IsResidentChangeTime 2 (inT births) (inA births) =
      IsResidentChangeTime 2 (exampleT 2) exampleA := by
    funext s
    simp only [IsResidentChangeTime, hh]
  have he (j : ℕ) (hj : j ≤ 2) (e : ℝ) :
      IsExtinctionTime 2 (inT births) (inA births) j e =
      IsExtinctionTime 2 (exampleT 2) exampleA j e := by
    by_cases h : j = 0
    · simp [IsExtinctionTime, hh, h]
    · simp [IsExtinctionTime, hh, h, birth_times (i := j) (by omega) hj]
  change ¬IsDegenerate 2 (inT births) (inA births)
  intro hd
  apply not_isDegenerate_example (n := 2) (by decide)
  rcases hd with h | ⟨j, hj, e, hE, hC⟩ | ⟨i, hi, hn, hC⟩
  · exact Or.inl (hh ▸ h)
  · refine Or.inr (Or.inl ⟨j, hj, e, (he j hj e) ▸ hE, ?_⟩)
    rcases hC with h | ⟨i, hi, hn, h⟩
    · exact Or.inl (hc ▸ h)
    · exact Or.inr ⟨i, hi, hn, h.trans (birth_times hi hn)⟩
  · exact Or.inr (Or.inr ⟨i, hi, hn, by rwa [hc, birth_times hi hn] at hC⟩)

example : ∃ C : ℕ, (allSlopes births).time ≤ C * 3 * 3 ∧
    slopeAt ((allSlopes births).ret.getD 2 []) (1 / 2) =
      slope 2 (inT births) (inA births) 2 (1 / 2) ∧
    slopeAt ((allSlopes births).ret.getD 2 []) (3 / 4) =
      slope 2 (inT births) (inA births) 2 (3 / 4) ∧
    slopeAt ((allSlopes births).ret.getD 1 []) (3 / 2) =
      slope 2 (inT births) (inA births) 1 (3 / 2) ∧
    slopeAt ((allSlopes births).ret.getD 0 []) 2 =
      slope 2 (inT births) (inA births) 0 2 := by
  obtain ⟨C, hC⟩ := allSlopes_time_correct
  have hslope : ∀ i, 1 ≤ i → i ≤ births.length →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ∧ inA births i = m := by
    intro i hi hlen
    change i ≤ 2 at hlen
    interval_cases i
    · exact ⟨1, by decide, by decide, by norm_num [inA, births, List.getD]⟩
    · exact ⟨2, by decide, by decide, by norm_num [inA, births, List.getD]⟩
  obtain ⟨hc, hv⟩ := hC 2 births ordered_births nondegenerate_births hslope
  exact ⟨C, hc, hv 2 (by decide) _ (by norm_num), hv 2 (by decide) _ (by norm_num),
    hv 1 (by decide) _ (by norm_num), hv 0 (by decide) _ (by norm_num)⟩

-- Three lines for births at times 1 and 4 with initial slope 1.
private noncomputable def halfLines : Array HalfLine :=
  #[⟨0, 0, 0, 1⟩, ⟨1, 0, 1, 0⟩, ⟨4, 1, 2, 2⟩]

-- The second birth advances the pointer once, leaving the next switch for the walk.
example :
    let p := advanceResidency 4 (0, 0) [(2, 1), (5, 2)]
    p.time = 1 ∧ p.ret = ((2, 1), [(5, 2)]) := by
  norm_num [advanceResidency]

-- The first trajectory dies before the second switch, so the walk visits two residencies.
example :
    let w := walkSlopes halfLines ⟨0, 0, 0, 1⟩ 0 0 [(2, 1), (5, 2)]
    w.time = 2 ∧ w.ret = [(0, 0), (2, -1), (3, 0)] := by
  norm_num [walkSlopes, halfLines, Array.getD, HalfLine.toLine, Line.eval]

-- The last birth reaches the final residency and stays there.
example :
    let w := walkSlopes halfLines ⟨4, 1, 2, 2⟩ 4 1 [(5, 2)]
    w.time = 2 ∧ w.ret = [(4, 1), (5, 0)] := by
  norm_num [walkSlopes, halfLines, Array.getD, HalfLine.toLine, Line.eval]

-- The middle trajectory reaches the final residency and dies there.
example :
    let w := walkSlopes halfLines ⟨1, 0, 1, 0⟩ 1 0 [(2, 1), (5, 2)]
    w.time = 3 ∧ w.ret = [(1, 1), (2, 0), (5, -1), (6, 0)] := by
  norm_num [walkSlopes, halfLines, Array.getD, HalfLine.toLine, Line.eval]
