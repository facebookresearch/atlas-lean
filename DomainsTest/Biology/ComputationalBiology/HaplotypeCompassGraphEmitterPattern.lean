/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterPatternRuns

/-! # Fragment-pattern and comparison run tests

The tests use actual bounded host runs, including exact labels, flags, accumulator order,
and preserved input/origin counters. They do not assert whole-emitter correctness.
-/

open Turing Function MetaMathlibExt.TM2Program
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

private def empty : ∀ k, List (Γ k) := fun _ => []
private def oneVertex : ∀ k, List (Γ k) := update empty .W (cnt true 4)

-- The first inequality fragment of a vertex preserves all counters and appends its row.
example : RunLe prog 56 ⟨some (.prepare (.vertex 6) .left .copy), true, oneVertex⟩
    ⟨some (.prepare (.vertex 7) .left .copy), false,
      update oneVertex .Z ((EmitRow.rowChunk 4 ⟨1, 2, false⟩).reverse)⟩ := by
  have hr := run_pattern (.vertex 6) 4 0 0 true oneVertex
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  change RunLe prog 56 _ ⟨some (.prepare (.vertex 7) .left .copy), false,
    update oneVertex .Z ((EmitRow.rowChunk 4 ⟨1, 2, false⟩).reverse ++ [])⟩ at hr
  simpa only [List.append_nil] using hr

private def bounds (u n : ℕ) : ∀ k, List (Γ k) :=
  update (update empty .U (cnt true u)) .N (cnt true n)

-- A valid first endpoint proceeds to the second bound check with both counters restored.
example : Run prog 7 ⟨some (.compare .firstBound), true, bounds 1 2⟩
    ⟨some (.compare .secondBound), false, bounds 1 2⟩ :=
  run_compare .firstBound 1 2 true (bounds 1 2) rfl rfl rfl rfl

-- Equality to the vertex count rejects before any loop detection.
example : Run prog 9 ⟨some (.compare .firstBound), false, bounds 2 2⟩
    ⟨some .done, false, bounds 2 2⟩ :=
  run_compare .firstBound 2 2 false (bounds 2 2) rfl rfl rfl rfl

private def endpoints (u v : ℕ) : ∀ k, List (Γ k) :=
  update (update empty .U (cnt true u)) .V (cnt true v)

-- A valid loop is ignored only at the separate, counter-restoring loop comparison.
example : Run prog 6 ⟨some (.compare .loop), true, endpoints 1 1⟩
    ⟨some (.clearEdge 0), false, endpoints 1 1⟩ :=
  run_compare .loop 1 1 true (endpoints 1 1) rfl rfl rfl rfl

-- A nonloop proceeds to the edge-budget/gadget phase, with both endpoints preserved.
example : Run prog 7 ⟨some (.compare .loop), false, endpoints 1 2⟩
    ⟨some .addBudget, false, endpoints 1 2⟩ :=
  run_compare .loop 1 2 false (endpoints 1 2) rfl rfl rfl rfl
