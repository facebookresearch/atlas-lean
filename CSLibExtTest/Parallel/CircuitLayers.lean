/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.CircuitLayers

/-! # Regression tests for fan-out, old-value reads, and circuit unrolling -/

open Cslib.Circuits Cslib.Circuits.ParallelBits

private def row (v : Fin 2) : Row (Fin 2) :=
  if v = 0 then ⟨.not, fun _ => 0⟩ else ⟨.and, fun _ => 0⟩

example (x : Fin 2 → Bool) : received 5 [row] x 1 = x 0 := by
  simp [received_fold, row, Boolean.interpretation]

example : ∃ c : Circuit Boolean.signature 2 2, c.size = 4 ∧ c.depth ≤ 2 ∧
    ∀ x, c.eval Boolean.interpretation x 1 = !(x 0) := by
  obtain ⟨c, hs, hd, hv⟩ := unroll_parallel [row, row]
  refine ⟨c, hs, hd, fun x => ?_⟩
  rw [hv]; simp [received_fold, row, Boolean.interpretation]
