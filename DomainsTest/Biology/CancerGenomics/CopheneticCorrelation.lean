/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.CopheneticCorrelation
import Mathlib.Tactic.NormNum

/-! # Regression checks for consensus matrices and cophenetic correlation -/

namespace DomainsTest.Biology.CancerGenomics.CopheneticCorrelation

open Domains.Biology.CancerGenomics.CopheneticCorrelation

local notation "SBS96" => Fin 6 × Fin 4 × Fin 4

-- Samples assigned to the same component are connected; samples in different ones are not.
example : connectivity (fun _ : Fin 2 => (0 : Fin 1)) 0 1 = 1 := by
  simp [connectivity]

example : connectivity ![(0 : Fin 2), 1] 0 1 = 0 := by
  simp [connectivity]

-- Two runs that agree give consensus one.
example : consensus (fun (_ : Fin 2) (_ : Fin 3) => (0 : Fin 1)) 0 2 = 1 := by
  norm_num [consensus, connectivity]

-- Three samples have three unordered pairs, each listed once in increasing order.
example : (samplePairs 3).card = 3 := by
  decide

example : ((0 : Fin 3), (2 : Fin 3)) ∈ samplePairs 3 := by
  decide

example : ((2 : Fin 3), (0 : Fin 3)) ∉ samplePairs 3 := by
  decide

-- The mean of a constant pair vector is that constant.
example : pairMean (fun _ _ : Fin 3 => (5 : ℝ)) = 5 := by
  have h : (samplePairs 3).card = 3 := by decide
  simp only [pairMean, Finset.sum_const, h, nsmul_eq_mul]
  norm_num

-- A constant pair vector has no correlation.
example : pairCorrelation (fun _ _ : Fin 3 => (1 : ℝ)) (fun _ _ => 0) = none := by
  simp [pairCorrelation]

-- With no runs the average error is zero.
example (A : Matrix SBS96 (Fin 2) ℕ) (W : Fin 0 → Matrix SBS96 (Fin 1) ℝ)
    (H : Fin 0 → Matrix (Fin 1) (Fin 2) ℝ) : averageError A W H = 0 := by
  simp [averageError]

end DomainsTest.Biology.CancerGenomics.CopheneticCorrelation
