/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.FunctionalImpactScore
import Mathlib.Tactic.NormNum

/-! Tests for the functional impact score: a column of five sequences in two subfamilies, where
a substitution at a position conserved within the mutated protein's subfamily but variable in
the family has family score `0` and specificity score `ln 3`; the clauses of the spec on that
column (non-vacuity); the single-subfamily case; and a fully conserved column, where the score
reaches its upper bound. -/

namespace DomainsTest.Biology.Omics.FunctionalImpactScore

open Domains.Biology.Omics.AlignmentColumnConservation
open Domains.Biology.Omics.FunctionalImpactScore

/-- One position of five aligned sequences: sequences `0`, `1`, `2` carry symbol `0`, and
sequences `3`, `4` carry symbol `1`. -/
private def column (j : Fin 5) (_ : Fin 1) : Fin 21 := if j.val < 3 then 0 else 1

/-- Two subfamilies: sequences `0`, `1`, `2` and sequences `3`, `4`. -/
private def twoSubfamilies (j : Fin 5) : Bool := decide (j.val < 3)

private theorem counts_column :
    (Finset.univ.filter fun j => column j 0 = 0).card = 3 ∧
      (Finset.univ.filter fun j => column j 0 = 1).card = 2 ∧
      (Finset.univ.filter fun j => twoSubfamilies j = twoSubfamilies 0 ∧ column j 0 = 0).card =
        3 ∧
      (Finset.univ.filter fun j => twoSubfamilies j = twoSubfamilies 0 ∧ column j 0 = 1).card =
        0 ∧
      (Finset.univ.filter fun j => twoSubfamilies j = twoSubfamilies 0).card = 3 := by
  decide +kernel

/-- Mutating sequence `0` from symbol `0` to symbol `1`: the family score is
`ln (3 / (2 + 1)) = 0`, the specificity score within the subfamily `{0, 1, 2}` is
`ln (3 / (0 + 1)) = ln 3`, and the functional impact score is `ln 3 / 2`. -/
example : functionalImpactScore column twoSubfamilies 0 0 1 (by decide) = Real.log 3 / 2 := by
  obtain ⟨h0, h1, hp0, hp1, -⟩ := counts_column
  simp only [functionalImpactScore, conservationScore_eq_log_ratio]
  rw [show column 0 0 = 0 from rfl, h0, h1, hp0, hp1]
  norm_num

/-- On the same column, `functionalImpactScore_spec` bounds the score by
`±(ln 5 + ln 3) / 2`, as the family has `5` sequences and the subfamily `3` (non-vacuity). -/
example : -(Real.log 5 + Real.log 3) / 2 ≤
      functionalImpactScore column twoSubfamilies 0 0 1 (by decide) ∧
    functionalImpactScore column twoSubfamilies 0 0 1 (by decide) ≤
      (Real.log 5 + Real.log 3) / 2 := by
  obtain ⟨-, hlo, hhi⟩ := functionalImpactScore_spec column twoSubfamilies 0 0 1 (by decide)
  have hNp := counts_column.2.2.2.2
  simp only [hNp, Nat.cast_ofNat] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- With all five sequences in one subfamily, the spec's first clause gives the family
conservation score `ln (3 / (2 + 1)) = 0`. -/
example : functionalImpactScore column (fun _ => ()) 0 0 1 (by decide) = 0 := by
  obtain ⟨hone, -, -⟩ := functionalImpactScore_spec column (fun _ => ()) 0 0 1 (by decide)
  obtain ⟨h0, h1, -⟩ := counts_column
  rw [hone (fun _ => rfl)]
  dsimp only
  rw [show column 0 0 = 0 from rfl, h0, h1]
  norm_num

/-- A column of five sequences that all carry symbol `0`, in one subfamily: mutating
sequence `0` to symbol `1` gives the score `ln 5 = (ln 5 + ln 5) / 2`, the upper bound of the
spec. -/
example : functionalImpactScore (fun (_ : Fin 5) (_ : Fin 1) => (0 : Fin 21)) (fun _ => ()) 0 0 1
    (by decide) = (Real.log 5 + Real.log 5) / 2 := by
  obtain ⟨hone, -, -⟩ := functionalImpactScore_spec (fun (_ : Fin 5) (_ : Fin 1) => (0 : Fin 21))
    (fun _ => ()) 0 0 1 (by decide)
  rw [hone (fun _ => rfl)]
  dsimp only
  have h0 : (Finset.univ.filter fun (_ : Fin 5) => (0 : Fin 21) = 0).card = 5 := by decide
  have h1 : (Finset.univ.filter fun (_ : Fin 5) => (0 : Fin 21) = 1).card = 0 := by decide
  rw [h0, h1]
  norm_num

end DomainsTest.Biology.Omics.FunctionalImpactScore
