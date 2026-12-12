/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.IBDHaplotypeScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the IBD haplotype score

Concrete segments on two chromosomes exercise the single-haplotype criterion with opposite
labels, the strict criterion with score `5/6`, and the sharp lower bound `1/2`. All three samples
have nonnegative lengths and positive total shared length.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094, equations
(1) and (2), section "Haplotype score classifier".
-/

namespace DomainsTest.Biology.IBDHaplotypeScore

open WantedExt.Biology.IBDHaplotypeScoreWanted

private noncomputable def singleLengths (s : Fin 2 × Fin 2) : ℝ :=
  if s.1 = 0 then (if s.2 = 0 then 2 else 0) else (if s.2 = 0 then 0 else 3)

private noncomputable def mixedLengths (s : Fin 2 × Fin 2) : ℝ :=
  if s.1 = 0 then (if s.2 = 0 then 3 else 1) else (if s.2 = 0 then 0 else 2)

private noncomputable def balancedLengths (s : Fin 2 × Fin 2) : ℝ :=
  if s.1 = 0 then 2 else 1

example : haplotypeScore Prod.fst singleLengths Prod.snd = 1 ∧
    ¬ ∃ c, 0 < haplotypeLength Prod.fst singleLengths Prod.snd c 0 ∧
      0 < haplotypeLength Prod.fst singleLengths Prod.snd c 1 := by
  have h := haplotypeScore_spec Prod.fst singleLengths
    (by intro s; unfold singleLengths; split_ifs <;> norm_num)
    (by norm_num [singleLengths, Fintype.sum_prod_type, Fin.sum_univ_two]) Prod.snd
  have hsingle : ∀ c, haplotypeLength Prod.fst singleLengths Prod.snd c 0 = 0 ∨
      haplotypeLength Prod.fst singleLengths Prod.snd c 1 = 0 := by
    intro c
    fin_cases c <;>
      norm_num [haplotypeLength, singleLengths, Fintype.sum_prod_type, Fin.sum_univ_two]
  have heq := h.2.1.2 hsingle
  refine ⟨heq, ?_⟩
  rw [← h.2.2, heq]
  exact lt_irrefl 1

example : haplotypeScore Prod.fst mixedLengths Prod.snd = 5 / 6 ∧
    haplotypeScore Prod.fst mixedLengths Prod.snd < 1 ∧
    ∃ c, 0 < haplotypeLength Prod.fst mixedLengths Prod.snd c 0 ∧
      0 < haplotypeLength Prod.fst mixedLengths Prod.snd c 1 := by
  have h := haplotypeScore_spec Prod.fst mixedLengths
    (by intro s; unfold mixedLengths; split_ifs <;> norm_num)
    (by norm_num [mixedLengths, Fintype.sum_prod_type, Fin.sum_univ_two]) Prod.snd
  have hboth : ∃ c, 0 < haplotypeLength Prod.fst mixedLengths Prod.snd c 0 ∧
      0 < haplotypeLength Prod.fst mixedLengths Prod.snd c 1 := by
    refine ⟨0, ?_⟩
    norm_num [haplotypeLength, mixedLengths, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hlt := h.2.2.2 hboth
  refine ⟨?_, hlt, h.2.2.1 hlt⟩
  norm_num [haplotypeScore, haplotypeLength, mixedLengths,
    Fintype.sum_prod_type, Fin.sum_univ_two]

example : haplotypeScore Prod.fst balancedLengths Prod.snd = 1 / 2 ∧
    (1 / 2 : ℝ) ≤ haplotypeScore Prod.fst balancedLengths Prod.snd ∧
    haplotypeScore Prod.fst balancedLengths Prod.snd ≤ 1 := by
  have h := haplotypeScore_spec Prod.fst balancedLengths
    (by intro s; unfold balancedLengths; split_ifs <;> norm_num)
    (by norm_num [balancedLengths, Fintype.sum_prod_type, Fin.sum_univ_two]) Prod.snd
  refine ⟨?_, h.1⟩
  norm_num [haplotypeScore, haplotypeLength, balancedLengths,
    Fintype.sum_prod_type, Fin.sum_univ_two]

end DomainsTest.Biology.IBDHaplotypeScore
