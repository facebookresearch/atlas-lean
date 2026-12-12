/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.PrefixImbalance
import Mathlib.Data.List.Infix

/-! # Endpoints and prefix violations of the imbalance constraint -/

open Cslib.Language

private theorem band_iff (w : List Bool) (k : ℕ) :
    w ∈ prefixImbalanceBand k ↔ w.inits.all (fun p =>
      decide (p.count true ≤ p.count false + k ∧ p.count false ≤ p.count true + k)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_inits]
  rfl

example : [] ∈ prefixImbalanceBand 0 := (band_iff _ _).mpr (by decide)
example : [false] ∉ prefixImbalanceBand 0 := by rw [band_iff]; decide
example : [true, false, false, true, true, false] ∈ prefixImbalanceBand 1 :=
  (band_iff _ _).mpr (by decide)

-- The net imbalance is zero, but leaving the band at the second letter is permanent.
example : [true, true, false, false] ∉ prefixImbalanceBand 1 := by
  rw [band_iff]; decide

example : [true, true, false, false] ∈ prefixImbalanceBand 4 := (band_iff _ _).mpr (by decide)

example (Q : Type) [Fintype Q] (D : DFA Bool Q) (h : D.accepts = prefixImbalanceBand 4) :
    10 ≤ Fintype.card Q := (prefixImbalanceBand_state_count 4).2 D h
