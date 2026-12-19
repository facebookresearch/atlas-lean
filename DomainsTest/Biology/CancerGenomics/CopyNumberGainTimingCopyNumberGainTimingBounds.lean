/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for singular and mixed-length copy-number gain timing

`DomainsTest.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds.singular`
applies the singular-history conclusion. The mixed-family example applies
`Domains.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds.copyNumberGainTiming_bounds` to two
histories with one and two gains, using different endpoints, and checks the attained
maximum of `2 / 3`.

Source: Z. Wang et al., "Evolving copy number gains promote tumor expansion and bolster
mutational diversification", Nature Communications 15 (2024) 2025, Methods, "Estimating the
upper bounds of SCNA timing", Eqs. (8)–(9) and the linear program after them,
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155).
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds

open Domains.Biology.CancerGenomics.CopyNumberGainTiming
open Domains.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds

/-- `DomainsTest.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds.singular`
checks non-injectivity for the singular balanced history with three gains. -/
public theorem singular :
    ¬Set.InjOn HistoryMatrix.gain51b.stateFreq (timeSimplex 3) :=
  (copyNumberGainTiming_bounds (α := Bool) (ι := Fin 4)).1 3
    HistoryMatrix.gain51b HistoryMatrix.det_gain51b

private abbrev gains : Bool → ℕ
  | false => 1
  | true => 2

private def histories : (h : Bool) → HistoryMatrix (Fin 2) (gains h)
  | false => HistoryMatrix.gain31
  | true => { copies := !![1, 2, 4; 1, 1, 0], stage_pos := by decide }

private def endpoint : (h : Bool) → Fin (gains h + 1)
  | false => 1
  | true => 0

private noncomputable def distribution : Fin 2 → ℝ := ![3 / 4, 1 / 4]

private theorem mixed_feasible :
    (![2 / 3, 0, 1 / 3] : Fin 3 → ℝ) ∈ (histories true).feasible distribution := by
  rw [HistoryMatrix.mem_feasible_iff_forall]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · norm_num [gains, Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [histories, distribution, HistoryMatrix.stageCopies,
      HistoryMatrix.toMatrix, Fin.sum_univ_succ]

private theorem mixed_upper (h : Bool) (t : Fin (gains h + 1) → ℝ)
    (ht : t ∈ (histories h).feasible distribution) : t (endpoint h) ≤ 2 / 3 := by
  obtain ⟨hn, hs, he⟩ := (histories h).mem_feasible_iff_forall.mp ht
  have hrow := he 1
  cases h
  · simp [gains, histories, HistoryMatrix.gain31, distribution,
      HistoryMatrix.stageCopies, HistoryMatrix.toMatrix, Fin.sum_univ_succ] at hs hrow
    change t 1 ≤ 2 / 3
    linarith
  · simp [gains, histories, distribution, HistoryMatrix.stageCopies,
      HistoryMatrix.toMatrix, Fin.sum_univ_succ] at hs hrow
    change t 0 ≤ 2 / 3
    linarith [hn 1]

example :
    ∃ (h : Bool) (t : Fin (gains h + 1) → ℝ), t ∈ (histories h).feasible distribution ∧
      IsGreatest {x : ℝ | ∃ (h' : Bool) (u : Fin (gains h' + 1) → ℝ),
        u ∈ (histories h').feasible distribution ∧ x = u (endpoint h')}
        (t (endpoint h)) ∧ t (endpoint h) = 2 / 3 := by
  obtain ⟨h, t, ht, hg⟩ := (copyNumberGainTiming_bounds (α := Bool) (ι := Fin 2)).2
    gains histories distribution ⟨true, _, mixed_feasible⟩ endpoint
  refine ⟨h, t, ht, hg, le_antisymm (mixed_upper h t ht) ?_⟩
  apply hg.2
  exact ⟨true, ![2 / 3, 0, 1 / 3], mixed_feasible, rfl⟩

end DomainsTest.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds
