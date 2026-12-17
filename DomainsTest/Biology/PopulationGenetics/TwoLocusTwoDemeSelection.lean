/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoLocusTwoDemeSelection
import Mathlib.Tactic.NormNum

open TwoLocusTwoDemeSelection MathlibExt.Biology.PopulationGenetics.Linkage

private noncomputable def uniformLandscape : Landscape :=
  ⟨1/2, 1/2, by norm_num, le_rfl, by norm_num, 0, ⟨le_rfl, zero_le_one⟩, 1, zero_lt_one, 1⟩

-- With equal effects and a central optimum the two intermediate haplotypes have higher fitness.
example : fitness uniformLandscape false (true, false) = 1 ∧
    fitness uniformLandscape false (true, true) = 0 := by
  norm_num [fitness, trait, uniformLandscape]

-- In both demes at the uniform law, p has zero derivative but AB is decreasing.
example : let v := field uniformLandscape 1 1 (fun _ _ => 1/4) false
    v (true, true) = -(1/8) ∧ alleleFreqFst v true = 0 := by
  norm_num [field, localField, fitness, trait, uniformLandscape,
    MathlibExt.Biology.PopulationGenetics.Selection.meanFitness, sum_four, linkageDiseq,
    alleleFreqFst, Fintype.sum_bool]

-- At fixation of opposite gametes, immigration supplies the one absent in the recipient.
example : field uniformLandscape 1 2 (fun k g => if g = (k, k) then 1 else 0)
    false (true, true) = 2 := by
  norm_num [field, localField, linkageDiseq]

-- Complete migrant replacement swaps the fixed demes after neutral selection and recombination.
example : generation (fun _ _ => 1) (1/2) 1
    (fun k g => if g = (k, k) then 1 else 0) false (true, true) = 1 := by
  have h : ({b ∈ ({true, false} : Finset Bool) | b = true}).card = 1 := by decide
  norm_num [generation, recombine, MathlibExt.Biology.PopulationGenetics.Selection.select,
    MathlibExt.Biology.PopulationGenetics.Selection.meanFitness, sum_four, alleleFreqFst,
    alleleFreqSnd, Fintype.sum_bool, h]
