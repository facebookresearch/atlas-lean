/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ActualRelationship

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.Kinship Pedigree

-- The younger full sib is not inbred: its parents are two founders.
private theorem fullSibs_inbreeding_three : fullSibs.inbreeding 3 = 0 := by
  rw [fullSibs.inbreeding_of_parents_eq_some (g := ![0, 1]) rfl, geneDropKinship_eq_kinship,
    fullSibs.kinship_of_lt_of_parents_eq_none (by decide) rfl]

-- For full sibs the covariance formulas give `Var(k̆₂) = 3/16` and `Cov(k̆₁, k̆₂) = -1/8`.
example : Var[fullSibs.ibdIndicator 2 3 2; coinLaw 4] = 3 / 16 ∧
    cov[fullSibs.ibdIndicator 2 3 1, fullSibs.ibdIndicator 2 3 2; coinLaw 4] = -1 / 8 := by
  obtain ⟨-, hvar, hcov, -, -, -, -, -, ⟨-, h1, h2, -⟩, -⟩ :=
    variance_actualRelationship fullSibs (i := 2) fullSibs_inbreeding_three
  rw [hvar, hcov 1 2 (by decide), h1, h2]
  norm_num

-- Averaging over two completely linked loci keeps the full-sib mean `R = 1/2` and the variance
-- `1/8`.
example :
    ∫ ω, (∑ l, fullSibs.actualRelationship 2 3 (ω l)) / ((2 : ℕ) : ℝ)
        ∂(coinLaw 4).map (fun ω (_ : Fin 2) => ω) = 1 / 2 ∧
      Var[fun ω : Fin 2 → Coins 4 => (∑ l, fullSibs.actualRelationship 2 3 (ω l)) / ((2 : ℕ) : ℝ);
        (coinLaw 4).map (fun ω (_ : Fin 2) => ω)] = 1 / 8 := by
  obtain ⟨-, -, -, -, -, -, -, hlink, ⟨-, h1, h2, hR, -⟩, -⟩ :=
    variance_actualRelationship fullSibs (i := 2) fullSibs_inbreeding_three
  obtain ⟨hE, hV⟩ := hlink 2 two_ne_zero
  refine ⟨hE.trans hR, ?_⟩
  rw [hV, hR, h1, h2]
  norm_num

-- The child of a selfing, with its two copies drawn from one parent.
private def selfed : Pedigree 2 where
  parents := ![none, some ![0, 0]]
  parents_lt i g h k := by
    fin_cases i <;> cases h
    fin_cases k <;> decide

-- When it inherits the same parental copy twice, all four pairs of its copies with themselves
-- are IBD, so no indicator equals `1`: the hypothesis that `j` is not inbred is needed.
example : ∃ ω, ∀ m : Fin 3, selfed.ibdIndicator 1 1 m ω = 0 := by
  refine ⟨fun _ _ => 0, fun m => ?_⟩
  have hc (k : Fin 2) : selfed.origin (fun _ _ => 0) (1, k) = (0, 0) := by
    rw [selfed.origin_of_parents_eq_some (g := ![0, 0]) rfl,
      selfed.origin_of_parents_eq_none (by fin_cases k <;> rfl)]
    fin_cases k <;> rfl
  have h4 : selfed.ibdPairs 1 1 (fun _ _ => 0) = 4 := by
    simp only [ibdPairs, hc]
    rfl
  simp only [ibdIndicator, h4]
  fin_cases m <;> rfl

-- Only `j` needs to be non-inbred: with the inbred child as `i` and its founder parent as `j`,
-- exactly one indicator equals `1`.
example (ω : Coins 2) : ∃! m : Fin 3, selfed.ibdIndicator 1 0 m ω = 1 :=
  (variance_actualRelationship selfed (selfed.inbreeding_of_parents_eq_none rfl)).1 ω
