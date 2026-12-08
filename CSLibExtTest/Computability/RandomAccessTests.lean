/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.RandomAccess

/-!
# Random-access machine checks

A one-read run returns the bit read and its address, and a configuration at a halt instruction
with a single output bit needs one unit of fuel.
-/

@[expose] public section

namespace RandomAccessTests

open Cslib.Computability.RandomAccess Turing

/-- Two stacks of bits: stack `0` holds the input and the address, stack `1` the output. -/
abbrev tm : FinTM2 where
  K := Fin 2
  kDecidableEq := inferInstanceAs (DecidableEq (Fin 2))
  Γ := fun _ => Bool
  k₀ := 0
  k₁ := 1
  Λ := Fin 3
  σ := Bool
  main := 0
  initialState := false
  m := fun l => if l = 2 then .push 1 (fun s => s) .halt else .goto fun _ => l + 1
  Γk₀Fin := inferInstanceAs (Fintype Bool)

/-- Label `1` reads one seed bit into the state and continues at label `2`, which pushes it
to the output stack and halts. -/
def machine : RandomAccessMachine where
  tm := tm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  addressStack := 0
  addressAlphabet := Equiv.refl Bool
  readLabel := fun l => if l = 1 then some (fun _ b => (b, 2)) else none

/-- The configuration about to jump to label `1`, with empty stacks. -/
def start : Configuration machine where
  code := some (.goto fun _ => (1 : Fin 3))
  state := false
  stk := fun _ => []

/-- A one-read run returns the bit at the empty address `0` and records that address. -/
example : run machine (fun j => decide (j = 0)) 5 start = some (true, [0]) := by
  decide

/-- The same run on a seed whose bit `0` is `false` returns `false`. -/
example : run machine (fun _ => false) 5 start = some (false, [0]) := by
  decide

/-- Empty input stack and the single output bit `true`. -/
def haltStacks (k : Fin 2) : List Bool := if k.val = 1 then [true] else []

/-- A configuration at a halt instruction with the single output bit `true`. -/
def halting : Configuration machine where
  code := some .halt
  state := false
  stk := haltStacks

/-- With zero fuel the halt instruction is not executed. -/
example : run machine (fun _ => false) 0 halting = none := by
  decide

/-- With one unit of fuel the run halts and returns the single output bit, with no reads. -/
example : run machine (fun _ => false) 1 halting = some (true, []) := by
  decide

end RandomAccessTests
