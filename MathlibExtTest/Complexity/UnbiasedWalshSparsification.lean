/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnbiasedWalshSparsification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (B : Finset (Finset (Fin n))) (h : 1 < B.card) :
    ∃ t : ℝ, 0 < t ∧ (∑ _i : B, min 1 (1/t)) = 1 := by
  have b : (1 : ℝ) < B.card := by exact_mod_cast h
  obtain ⟨t,pos,unit,_⟩ := unbiased_walsh_sparsification B (fun _ => 1) (by simp) 1 one_pos b
  exact ⟨t,pos,by simpa using unit⟩
