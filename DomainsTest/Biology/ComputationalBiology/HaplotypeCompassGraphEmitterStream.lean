/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterStreamRuns

/-! # Composed stream and finish behavior tests

These tests exercise the complete physical finish and accepted edge stream, with ordered
row batches, repeated nonloops, ignored valid loops, and explicit counter/scratch conditions.
-/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

example (z : List Bool) : ∃ w, RunLe prog 0
    ⟨some (.edgeRead true), true, edgeState 3 12 0 0 [] z⟩
    ⟨some (.edgeRead true), w, edgeState 3 12 0 0 [] z⟩ := by
  simpa [edgeWords, edgeBatchChunks, nonloops] using run_edge_stream 3 [] (by simp) 12 z true

-- A valid loop contributes neither rows nor budget.
example (z : List Bool) : ∃ w, RunLe prog 1984
    ⟨some (.edgeRead true), false, edgeState 3 12 0 0 (edgeWords [(1, 1)]) z⟩
    ⟨some (.edgeRead true), w, edgeState 3 12 0 0 [] z⟩ := by
  simpa [edgeBatchChunks, nonloops] using
    run_edge_stream 3 [(1, 1)] (by simp) 12 z false

-- A repeated nonloop contributes two ordered row batches and six budget units.
example (z : List Bool) : ∃ w, RunLe prog 3968
    ⟨some (.edgeRead true), true, edgeState 3 12 0 0 (edgeWords [(1, 2), (1, 2)]) z⟩
    ⟨some (.edgeRead true), w, edgeState 3 18 0 0 []
      ((((edgeConstraints (1, 2) ++ edgeConstraints (1, 2)).flatMap
        (EmitRow.rowChunk 10))).reverse ++ z)⟩ := by
  simpa [edgeBatchChunks, nonloops, List.flatMap_append] using
    run_edge_stream 3 [(1, 2), (1, 2)] (by simp) 12 z true

private def empty : ∀ k, List (Γ k) := fun _ => []
private def finishStart (bits out : List Bool) : ∀ k, List (Γ k) :=
  update (update (update (update empty .Kb (cnt true 3)) .W (cnt true 4))
    .Z bits.reverse) .O out

-- All output phases compose with width framing, row order and the old output suffix intact.
example (bits out : List Bool) : ∃ U, RunLe prog (5583 + bits.length)
    ⟨some .finishBudget, true, finishStart bits out⟩ ⟨some .done, false, U⟩ ∧
    U .O = delimit (Computability.encodeNat 4) ++ bits ++
      false :: (Computability.encodeNat 3 ++ out) := by
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    run_finish 3 4 bits out true (finishStart bits out) rfl rfl rfl rfl rfl rfl rfl rfl
