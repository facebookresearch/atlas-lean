/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.TuringCompleteVectorField

@[expose] public section

/-!
# Tests for Turing-complete vector fields

These tests exercise the tape-window convention used by the definition: the centre cell, the two
outward-ordered halves, and a machine that writes the centre cell before halting.
-/

set_option autoImplicit false

open Cslib.Turing Relation

namespace CSLibExtTest.Computability.TuringCompleteVectorField

open CSLibExt.Computability

/-- Write `true` at the head and halt without moving. -/
def writeTrue : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _ _ := (⟨some true, none⟩, none)

/-- A tape with `false` immediately to the left of the head and `true` immediately to its right. -/
def sampleInput : BiTape Bool where
  head := none
  left := StackTape.mapSome [false]
  right := StackTape.mapSome [true]

/-- The radius-one output expected after `writeTrue` runs on `sampleInput`. -/
def sampleOutput : OutputWindow Bool 1 where
  left _ := some false
  head := some true
  right _ := some true

/-- The output window reads the cells immediately to the left and right outwards from the head. -/
example : sampleOutput.Matches (sampleInput.write (some true)) := by
  simp [OutputWindow.Matches, sampleInput, sampleOutput, StackTape.mapSome, BiTape.write]

/-- The machine halts after one step with the prescribed radius-one output. -/
example : HaltsWithOutputWindow writeTrue sampleInput sampleOutput := by
  refine ⟨⟨none, sampleInput.write (some true)⟩, ReflTransGen.single rfl, rfl, ?_⟩
  simp [OutputWindow.Matches, sampleInput, sampleOutput, StackTape.mapSome, BiTape.write]

/-- At radius zero, matching checks only the symbol under the head. -/
example (head : Option Bool) :
    (OutputWindow.mk (fun i : Fin 0 ↦ i.elim0) head (fun i : Fin 0 ↦ i.elim0)).Matches
      { head := head, left := ∅, right := ∅ } := by
  simp [OutputWindow.Matches]

end CSLibExtTest.Computability.TuringCompleteVectorField
