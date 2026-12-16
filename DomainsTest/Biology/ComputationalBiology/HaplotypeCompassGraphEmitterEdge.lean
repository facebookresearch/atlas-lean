/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterEdgeRuns

/-! # Physical endpoint parsing and complete edge-gadget tests

The tests retain arbitrary graph-input and output suffixes and check all nine row fragments,
all four restored/cleared endpoint counters, and separate range/loop comparison phases.
-/

open Turing Function MetaMathlibExt.TM2Program
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

example (xs z : List Bool) : Run prog 5
    ⟨some (.edgeRead true), false,
      edgeState 3 12 0 0 (cnt true 1 ++ false :: (cnt true 2 ++ false :: xs)) z⟩
    ⟨some (.compare .firstBound), false, edgeState 3 12 1 2 xs z⟩ :=
  run_read_edge 3 12 1 2 xs z false

example (xs z : List Bool) : RunLe prog 39
    ⟨some (.compare .firstBound), true, edgeState 3 12 1 2 xs z⟩
    ⟨some .addBudget, false, edgeState 3 12 1 2 xs z⟩ :=
  run_bound_checks 3 12 1 2 (by decide) (by decide) xs z true

-- A loop reaches cleanup without entering any edge-fragment printing label.
example (xs z : List Bool) : RunLe prog 39
    ⟨some (.compare .firstBound), false, edgeState 3 12 1 1 xs z⟩
    ⟨some (.clearEdge 0), false, edgeState 3 12 1 1 xs z⟩ :=
  run_bound_checks 3 12 1 1 (by decide) (by decide) xs z false

example (xs z : List Bool) : RunLe prog 16
    ⟨some (.clearEdge 0), true, edgeState 3 12 1 2 xs z⟩
    ⟨some (.edgeRead true), false, edgeState 3 12 0 0 xs z⟩ :=
  run_clearEdge 3 12 1 2 xs z true

example (xs z : List Bool) : RunLe prog 1924
    ⟨some (.prepare (.edge 0) .left .copy), false, edgeState 3 15 1 2 xs z⟩
    ⟨some (.edgeRead true), false, edgeState 3 15 0 0 xs
      (((edgeConstraints (1, 2)).flatMap (EmitRow.rowChunk 10)).reverse ++ z)⟩ :=
  run_edge_rows 3 15 1 2 (by decide) (by decide) xs z false

-- Reading an empty second endpoint rejects, rather than completing an edge prefix.
example (z : List Bool) : Run prog 1
    ⟨some .secondRead, false, edgeState 3 12 1 0 [] z⟩
    ⟨some .done, true, edgeState 3 12 1 0 [] z⟩ :=
  run_secondRead_empty false (edgeState 3 12 1 0 [] z) rfl
