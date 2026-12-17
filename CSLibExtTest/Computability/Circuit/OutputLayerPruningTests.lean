/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.OutputLayerPruning
import Cslib.Computability.Circuit.Boolean.Basic
import Mathlib.Data.Fin.VecNotation
meta import CSLibExt.Computability.Circuit.OutputLayerPruning
meta import Cslib.Computability.Circuit.Boolean.Basic
meta import Mathlib.Data.Fin.VecNotation

/-! # Gate removal and index translation on a two-input program -/

open Cslib.Circuits Cslib.Circuits.Boolean

-- The NOT chain reaches depth three at gate 2, before the designated AND at gate 4.
-- Deleting the chain's tip therefore shifts both an argument of the AND and the output.
private def interleaved : Circuit signature 2 1 :=
  let p : Program signature 2 1 := .gate .empty ⟨.not, fun _ => .input 0⟩
  let q := p.gate ⟨.not, fun _ => .gate 0⟩
  let r := q.gate ⟨.not, fun _ => .gate 1⟩
  let s := r.gate ⟨.not, fun _ => .input 1⟩
  ⟨s.gate ⟨.and, ![.gate 0, .gate 3]⟩, fun _ => .gate 4⟩

#guard interleaved.program.depth == 3 && interleaved.outputDepths 0 == 2
#guard interleaved.pruneToOutput.size == 4 && interleaved.pruneToOutput.program.depth == 2
#guard match interleaved.pruneToOutput.outputs 0 with
  | .gate j => j.val == 3
  | .input _ => false
#guard [false, true].all fun a => [false, true].all fun b =>
  interleaved.pruneToOutput.eval interpretation ![a, b] 0 == (!a && !b)

-- Designating an input instead makes even the depth-one gates too deep.
private def bypass : Circuit signature 2 1 := ⟨interleaved.program, fun _ => .input 1⟩

#guard bypass.pruneToOutput.size == 0 && bypass.pruneToOutput.outputs 0 == Wire.input 1
#guard bypass.pruneToOutput.eval interpretation ![false, true] 0
#guard !(bypass.pruneToOutput.eval interpretation ![true, false] 0)

example {n : ℕ} (c : Circuit signature n 1) : ∃ q : Circuit signature n 1,
    q.size ≤ c.size ∧ q.eval interpretation = c.eval interpretation ∧
    ∀ j, q.program.depths j ≤ q.outputDepths 0 := by
  obtain ⟨hs, he, _, hd⟩ := c.pruneToOutput_spec interpretation
  exact ⟨c.pruneToOutput, hs, he, fun j => (c.pruneToOutput.program.depths_le_depth j).trans_eq hd⟩

#print axioms Circuit.pruneToOutput
#print axioms Circuit.pruneToOutput_spec
