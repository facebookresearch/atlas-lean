/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.BirthDeathComparison
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the comparison with a birth–death chain

* The symmetric gambler's ruin on `{0, 1, 2, 3}` (up and down with probability `1 / 2` from the
  interior states) is a birth–death chain with absorbing endpoints, its fixation probability from
  `1` is `1 / 3` (`BirthDeathChain.IsAbsorbingChain.eq_fixationProb_of_up_pos`), and it increases
  with the initial state (`BirthDeathChain.IsAbsorbingChain.fixationProb_le_succ_of_down_pos`).
* The maximum principle for subharmonic functions (`Matrix.nonpos_of_subharmonic`) on the
  gambler's ruin on `{0, 1, 2}`.
-/

namespace MathlibExtTest.Probability.MarkovChain.BirthDeathComparison

open Filter Matrix MathlibExt.Probability

-- The symmetric gambler's ruin on `{0, 1, 2, 3}`.
private noncomputable def half (i : ℕ) : ℝ := if 0 < i ∧ i < 3 then 1 / 2 else 0

private theorem half_isAbsorbingChain : BirthDeathChain.IsAbsorbingChain half half 3 := by
  refine ⟨fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, by simp [half], by simp [half],
    by simp [half], by simp [half]⟩ <;> unfold half <;> split_ifs <;> norm_num

-- From `1`, the symmetric gambler's ruin reaches `3` with probability `1 / 3`.
example : BirthDeathChain.fixationProb half half 3 1 = 1 / 3 := by
  have h := half_isAbsorbingChain.eq_fixationProb_of_up_pos (by norm_num)
    (fun i hi0 hi3 => by simp [half, hi0, hi3]) (ψ := fun i => (i : ℝ) / 3) (by simp)
    (by norm_num) (fun i hi0 hi3 => ?_) (i := 1) (by norm_num)
  · norm_num at h
    exact h.symm
  · interval_cases i <;> norm_num [half]

-- The fixation probability increases with the initial state.
example : BirthDeathChain.fixationProb half half 3 1 ≤ BirthDeathChain.fixationProb half half 3 2 :=
  half_isAbsorbingChain.fixationProb_le_succ_of_down_pos
    (fun i hi0 hi3 => by simp [half, hi0, hi3]) 1

-- The gambler's ruin on `{0, 1, 2}`.
private noncomputable def ruin : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 2, 0, 1 / 2; 0, 0, 1]

private theorem ruin_mem : ruin ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ruin]
  · fin_cases i <;> norm_num [ruin, Fin.sum_univ_three]

private theorem ruin_reach : ∀ x ∉ ({0, 2} : Set (Fin 3)),
    ∃ n, ∃ b ∈ ({0, 2} : Set (Fin 3)), 0 < (ruin ^ n) x b := by
  intro x hx
  have hx1 : x = 1 := by
    fin_cases x <;> simp_all
  subst hx1
  exact ⟨1, 2, by simp, by norm_num [ruin]⟩

-- A function at most the mean of its neighbours at `1`, and nonpositive at `0` and `2`, is
-- nonpositive at `1`.
example (d : Fin 3 → ℝ) (h1 : d 1 ≤ (d 0 + d 2) / 2) (h0 : d 0 ≤ 0) (h2 : d 2 ≤ 0) : d 1 ≤ 0 := by
  refine nonpos_of_subharmonic ruin_mem ruin_reach (fun x hx => ?_) ?_ 1
  · have hx1 : x = 1 := by
      fin_cases x <;> simp_all
    subst hx1
    simp only [ruin, Fin.sum_univ_three]
    norm_num
    linarith
  · rintro b (rfl | rfl)
    · exact h0
    · exact h2

end MathlibExtTest.Probability.MarkovChain.BirthDeathComparison
