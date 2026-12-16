/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterRuns

/-! # Host-component execution tests

These tests instantiate the actual embedded row, copy, and clearing runs. They are not a
claim that the full emitter executes correctly or satisfies a polynomial bound.
-/

open Turing Function MetaMathlibExt.TM2Program
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

private def empty : ∀ k, List (Γ k) := fun _ => []

private def rowStart (width left right : ℕ) (suffix : List Bool) : ∀ k, List (Γ k) :=
  update (update (update (update empty .W (cnt true width)) .L (cnt true left))
    .R (cnt true right)) .Z suffix

-- Arbitrary suffixes are retained for a genuine row, while all other host stacks are preserved.
example (suffix : List Bool) :
    RunLe prog 33 ⟨some (.row (.edge 6) .copyL), true, rowStart 2 1 2 suffix⟩
      ⟨some (.clear (.edge 6) .left), false,
        update (rowStart 2 1 2 suffix) .Z
          ((EmitRow.rowChunk 2 ⟨1, 2, false⟩).reverse ++ suffix)⟩ := by
  have hr := run_row (.edge 6) 2 1 2 true (rowStart 2 1 2 suffix)
    rfl rfl rfl rfl rfl rfl rfl
  exact hr.mono (by decide)

-- The general host theorem also covers coincident positions, with left-position precedence.
example :
    RunLe prog 24 ⟨some (.row (.vertex 0) .copyL), false, rowStart 2 0 0 []⟩
      ⟨some (.clear (.vertex 0) .left), false,
        update (rowStart 2 0 0 []) .Z ((EmitRow.rowChunk 2 ⟨0, 0, true⟩).reverse)⟩ := by
  have hr := run_row (.vertex 0) 2 0 0 false (rowStart 2 0 0 [])
    rfl rfl rfl rfl rfl rfl rfl
  change RunLe prog 24 _ ⟨some (.clear (.vertex 0) .left), false,
    update (rowStart 2 0 0 []) .Z ((EmitRow.rowChunk 2 ⟨0, 0, true⟩).reverse ++ [])⟩ at hr
  simpa only [List.append_nil] using hr

-- A reference-origin copy has an empty source and leaves its target empty.
example : Run prog 2 ⟨some (.prepare (.vertex 0) .left .copy), true, empty⟩
    ⟨some (.prepare (.vertex 0) .left .offset), false, update empty .L []⟩ :=
  run_copy (.vertex 0) .left 0 true empty rfl rfl rfl

-- A selector-origin copy restores its source, copying all units into the right endpoint.
example : Run prog 8
    ⟨some (.prepare (.vertex 0) .right .copy), false, update empty .Vb (cnt true 3)⟩
    ⟨some (.prepare (.vertex 0) .right .offset), false,
      update (update empty .Vb (cnt true 3)) .R (cnt true 3)⟩ :=
  run_copy (.vertex 0) .right 3 false (update empty .Vb (cnt true 3)) rfl rfl rfl

example : Run prog 4 ⟨some (.clear (.edge 0) .left), true, update empty .L (cnt true 3)⟩
    ⟨some (.clear (.edge 0) .right), false, update (update empty .L (cnt true 3)) .L []⟩ :=
  run_clear (.edge 0) .left 3 true (update empty .L (cnt true 3)) rfl

-- The last edge fragment exits its right-counter clearing phase into edge-counter cleanup.
example : Run prog 1 ⟨some (.clear (.edge 8) .right), false, empty⟩
    ⟨some (.clearEdge 0), false, update empty .R []⟩ :=
  run_clear (.edge 8) .right 0 false empty rfl
