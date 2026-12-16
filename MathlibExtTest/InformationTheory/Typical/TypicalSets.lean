/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.Typical.TypicalSets
import Mathlib.Tactic.NormNum

open InformationTheory Finset MathlibExt.InformationTheory.RandomCodingBound

-- Under a point mass the constant word is typical for every positive tolerance.
example (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    (fun _ : Fin (n + 1) => true) ∈ typicalWords (PMF.pure true) ε (n + 1) := by
  simp [typicalWords, blockInputProb, hε.le]

-- A perfectly correlated binary source never emits the mixed letter (false,true),
-- even when both letters have positive marginal probability.
example (p : PMF Bool) (ε : ℝ) : (fun _ : Fin 1 => (false, true)) ∉
    jointlyTypicalWords (p.map fun b => (b, b)) ε 1 := by
  intro h
  simp only [jointlyTypicalWords, typicalWords, mem_inter, mem_filter, mem_univ, true_and] at h
  have hp := h.1.1.1
  simp [blockInputProb, PMF.map_apply, tsum_fintype] at hp
