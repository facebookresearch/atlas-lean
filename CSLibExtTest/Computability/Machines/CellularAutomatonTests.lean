/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.CellularAutomaton
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-! # Tests for cellular automata on `ℤ^d` -/

namespace Cslib.Computability.CellularAutomaton

/-- The cell `+1` of the integer line. -/
private abbrev one : Fin 1 → ℤ := fun _ => 1

/-- Neighbourhood `(0, +1)` on the Boolean integer line; the rule returns its second input. -/
private def readRight : CellularAutomaton 1 Bool where
  n := 2
  offsets := ![0, one]
  offsets_injective := by decide
  localRule := fun v => v 1

/-- The configuration with a single true cell, at `+1`. -/
private def single : Configuration 1 Bool := fun x => decide (x 0 = 1)

-- The output at `0` reads the cell `0 + 1`, so it is true; reading `0 - 1` would give false.
example : readRight.globalTrans single 0 = true := by
  simp [globalTrans, readRight, single]

-- The output at `+1` reads the cell `+2`, which is false.
example : readRight.globalTrans single one = false := by
  simp [globalTrans, readRight, single, one]

/-- The shift in the opposite direction, reading the cell at `-eᵢ`. -/
private def unshift (d : ℕ) (S : Type*) [Finite S] (i : Fin d) : CellularAutomaton d S where
  n := 1
  offsets := fun _ => -(Pi.single i (1 : ℤ) : Fin d → ℤ)
  offsets_injective := fun a b _ => Subsingleton.elim a b
  localRule := fun v => v 0

-- The shift moves the configuration one step: the output at `0` is the input at `+1`.
example : (shift 1 Bool 0 : CellularAutomaton 1 Bool).globalTrans single 0 = true := by
  simp [globalTrans, shift, single]

-- Both compositions of a shift with the opposite shift are the identity.
example (d : ℕ) (S : Type*) [Finite S] (i : Fin d) :
    (shift d S i).IsReversible :=
  ⟨unshift d S i,
    by funext c x; simp [globalTrans, shift, unshift],
    by funext c x; simp [globalTrans, shift, unshift]⟩

/-- The automaton whose rule ignores its inputs and returns `true`. -/
private def constTrue : CellularAutomaton 1 Bool where
  n := 0
  offsets := Fin.elim0
  offsets_injective := fun a => Fin.elim0 a
  localRule := fun _ => true

-- A constant rule is nilpotent: its first iterate sends every configuration to all-true.
example : constTrue.IsNilpotent := ⟨1, le_rfl, fun _ => true, fun _ => rfl⟩

-- The shift is not nilpotent: its iterates move the single true cell but never erase it.
example : ¬ (shift 1 Bool 0 : CellularAutomaton 1 Bool).IsNilpotent := by
  rintro ⟨n, -, e, h⟩
  have h1 := congrFun (h (fun _ => true)) 0
  have h2 := congrFun (h (fun _ => false)) 0
  rw [Function.iterate_fixed (f := (shift 1 Bool 0 : CellularAutomaton 1 Bool).globalTrans) rfl] at h1
  rw [Function.iterate_fixed (f := (shift 1 Bool 0 : CellularAutomaton 1 Bool).globalTrans) rfl] at h2
  simp_all

end Cslib.Computability.CellularAutomaton
