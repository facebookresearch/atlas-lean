/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength

/-! # Tests for class lengths, first-wait weights and their state indices -/

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open VariableSFS KingmanBlockCounting

-- The tests deliberately export no API.
set_option linter.privateModule false

noncomputable section

-- Unit size has unit pair intensity and integrable pair survival, so the analytic domain
-- is inhabited independently of any statement about representation of general spectra.
example : Admissible (fun _ => 1) := by
  refine ⟨fun _ _ => one_pos, fun _ _ => intervalIntegrable_const, ?_⟩
  simpa [cumRate] using exp_neg_integrableOn_Ioi 0 (b := 1) one_pos

example : classWeight 4 3 (lineageIndex (1 : Fin 3)) = -2 := by
  rw [classWeight_eq_shifted]
  norm_num [Fin.sum_univ_succ, sfsKernel, lineageIndex, blockCountingRightEigen,
    blockCountingLeftEigen, Nat.choose, Nat.ascFactorial, Nat.descFactorial, Nat.factorial,
    Fin.last]

-- Neither padding state contributes even when it has a nonzero input value.
example : (∑ s : Fin 5, if 2 ≤ s.val then (s.val : ℝ) + 10 else 0) = 39 := by
  rw [sum_masked_eq_shifted 4 (fun s => (s.val : ℝ) + 10)]
  norm_num [Fin.sum_univ_succ, lineageIndex]
