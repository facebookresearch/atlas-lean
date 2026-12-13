/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.EstateConcentrationTrace
import Mathlib.Tactic

open MathlibExt.GameTheory.EstateConcentrationTrace

example (Q : ℕ → ℝ) (h : observes (fun _ : Fin 2 => 2) Q) : Q 2=2 := by
  have e := h 2 1 (by norm_num) (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two] at e; exact e
