/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.UNSATCoNPCompleteComplete

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPCompleteTest

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete
open Cslib.Logic.LegacyPL

/-- Positive test: `unsatDec` belongs to `coNP` and polynomial-time many-one reduces to itself. -/
theorem test_unsat_mem_coNP_and_self_red :
    unsatDec ∈ coNP ∧ Cslib.CookLevin.PolyManyOneRed unsatDec unsatDec :=
  ⟨unsat_conp_complete.1, unsat_conp_complete.2 unsatDec unsat_conp_complete.1⟩

/-- Positive nonzero test: the unsatisfiable 1-variable CNF `(x₀) ∧ (¬x₀)` is accepted by
`unsatDec`. -/
theorem test_unsatDec_accepts_contradiction :
    unsatDec (bitEncode ((1 : ℕ), ([[(0, true)], [(0, false)]] : CNF))) = true := by
  unfold unsatDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · intro c hc l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp at hl <;> simp [hl]
  · intro assign hsat
    rw [CNF.satisfies_def] at hsat
    have h1 := hsat [(0, true)] (by simp)
    have h2 := hsat [(0, false)] (by simp)
    simp only [CNFClause.satisfies_def, List.mem_singleton, exists_eq_left] at h1 h2
    simp only [show (0 : ℕ) < 1 by decide, ↓reduceDIte] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2

/-- Genuine negative boundary test: a satisfiable CNF `(x₀)` with valid variable bound is
rejected by `unsatDec`, dropping the variable bound (`n = 0` on `(x₀) ∧ (¬x₀)`) also causes
`unsatDec` to reject despite the formula being unsatisfiable, and the empty malformed input `[]`
is rejected. -/
theorem test_unsatDec_negative_boundaries :
    unsatDec (bitEncode ((1 : ℕ), ([[(0, true)]] : CNF))) = false ∧
      unsatDec (bitEncode ((0 : ℕ), ([[(0, true)], [(0, false)]] : CNF))) = false ∧
      unsatDec [] = false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold unsatDec
    rw [bitDecode_bitEncode]
    simp only [decide_eq_false_iff_not, not_and, not_forall, not_not]
    intro _
    refine ⟨fun _ => true, ?_⟩
    simp [CNF.satisfies_def, CNFClause.satisfies_def]
  · unfold unsatDec
    rw [bitDecode_bitEncode]
    simp only [decide_eq_false_iff_not, not_and]
    intro hb
    have := hb [(0, true)] (by simp) (0, true) (by simp)
    omega
  · unfold unsatDec
    have hnone : bitDecode (α := ℕ × CNF) [] = none := rfl
    rw [hnone]

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPCompleteTest
