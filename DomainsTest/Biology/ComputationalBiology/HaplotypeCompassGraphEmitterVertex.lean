/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterVertexRuns

/-! # Complete vertex-loop tests

These runs cover zero vertices, one full twelve-row gadget, and two consecutive gadgets,
with arbitrary retained input and reverse-accumulator suffixes. Edge parsing is not asserted.
-/

open Turing Function MetaMathlibExt.TM2Program
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

example (xs z : List Bool) (v : Bool) : RunLe prog 1
    ⟨some .vertexLoop, v, vertexState 0 0 xs z⟩
    ⟨some (.edgeRead true), false, vertexState 0 0 xs z⟩ := by
  simpa [vertexBatchChunks] using run_vertices 0 0 0 rfl xs z v

example (xs z : List Bool) : RunLe prog 1251
    ⟨some .vertexLoop, true, vertexState 1 0 xs z⟩
    ⟨some (.edgeRead true), false, vertexState 1 1 xs
      (((vertexConstraints 0).flatMap (EmitRow.rowChunk 4)).reverse ++ z)⟩ := by
  simpa [vertexBatchChunks] using run_vertices 1 1 0 rfl xs z true

example (xs z : List Bool) : RunLe prog 3797
    ⟨some .vertexLoop, false, vertexState 2 0 xs z⟩
    ⟨some (.edgeRead true), false, vertexState 2 2 xs
      ((((vertexConstraints 0 ++ vertexConstraints 1).flatMap (EmitRow.rowChunk 7))).reverse ++ z)⟩ := by
  simpa [vertexBatchChunks, List.flatMap_append] using run_vertices 2 2 0 rfl xs z false
