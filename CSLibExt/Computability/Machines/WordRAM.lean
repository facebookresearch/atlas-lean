/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Basic

/-!
# The fixed-width word-RAM model

A machine has a statically sized memory of words, indexed by words when in range. A load or
store accesses one memory cell. The arithmetic steps and comparisons use immediate operands or
scratch registers and do not also access data memory. Time counts these abstract machine steps,
not the time spent evaluating the Lean model. The logarithmic word-size regime is a separate
condition on a family of widths.

Sources: E. Demaine, *6.851: Advanced Data Structures*, Lecture 11, §§2.1–2.2; V. Vassilevska
Williams, *On some fine-grained questions in algorithms and complexity*, ICM 2018, §1, as
cited by the ATLAS word-RAM article. The unsigned arithmetic, invalid-address and zero-divisor
conventions below specify this model. It does not replace ATLAS's unbounded register RAM.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.WordRAM

/-- The `w`-bit words, represented by the unsigned integers below `2^w`. -/
abbrev Word (w : Nat) := Fin (2 ^ w)

/-- Keep the low `w` bits of a natural number. -/
def wordOfNat (w x : Nat) : Word w :=
  ⟨x % 2 ^ w, Nat.mod_lt _ (pow_pos (by decide : 0 < (2 : Nat)) w)⟩

/-- A positive word width, `cells` addressable data slots, and a fixed finite bank of scratch
registers. `cells ≤ 2^width` is the discrete word-addressability condition, corresponding to
`width ≥ log₂ cells` when `cells` is positive. The scratch registers are not data slots. -/
structure Config where
  width : Nat
  cells : Nat
  registers : Nat
  width_pos : 0 < width
  addressable : cells ≤ 2 ^ width

/-- Encode a valid data-cell index as a word of the configured width. -/
def Config.address (C : Config) (i : Fin C.cells) : Word C.width :=
  ⟨i.val, i.isLt.trans_le C.addressable⟩

/-- A word denotes a data-cell index exactly when its unsigned value is in range. -/
def Config.index? (C : Config) (addr : Word C.width) : Option (Fin C.cells) :=
  if h : addr.val < C.cells then some ⟨addr.val, h⟩ else none

/-- An input resident in `n` data slots fits in the address space whenever `n ≤ C.cells`. -/
theorem Config.input_fits (C : Config) {n : Nat} (h : n ≤ C.cells) : n ≤ 2 ^ C.width :=
  h.trans C.addressable

/-- The program counter, the `C.cells` data words and the fixed bank of scratch registers.
The program counter indexes code, not data memory. -/
structure State (C : Config) where
  pc : Nat
  memory : Fin C.cells → Word C.width
  regs : Fin C.registers → Word C.width

/-- A word operand is immediate or read from a named scratch register. Neither form reads a
cell of data memory. -/
inductive Operand (C : Config) where
  | imm (word : Word C.width)
  | reg (r : Fin C.registers)

/-- Read an operand from the instruction or its scratch register. -/
def Operand.value {C : Config} (o : Operand C) (s : State C) : Word C.width :=
  match o with
  | .imm w => w
  | .reg r => s.regs r

/-- Equality, disequality and the four unsigned order comparisons. -/
inductive Comparison where
  | eq | ne | lt | le | gt | ge

/-- Test a comparison of the unsigned values of two words. -/
def Comparison.test {w : Nat} (op : Comparison) (a b : Word w) : Bool :=
  match op with
  | .eq => decide (a.val = b.val)
  | .ne => decide (a.val ≠ b.val)
  | .lt => decide (a.val < b.val)
  | .le => decide (a.val ≤ b.val)
  | .gt => decide (b.val < a.val)
  | .ge => decide (b.val ≤ a.val)

/-- The fixed binary word operations: arithmetic, bitwise operations, logical shifts and
comparisons returning a word. Unary bit complementation is an instruction of its own. -/
inductive BinaryOp where
  | add | sub | mul | div | rem
  | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  | compare (op : Comparison)

/-- Evaluate a binary operation on two unsigned `w`-bit words. Addition, subtraction and
multiplication wrap modulo `2^w`. Unsigned quotient and remainder are undefined for divisor
zero. Shifts zero-fill, returning zero if the shift amount is at least `w`. A comparison gives
the word for one if true or zero if false (the machine requires positive width). -/
def BinaryOp.eval {w : Nat} (op : BinaryOp) (a b : Word w) : Option (Word w) :=
  match op with
  | .add => some (wordOfNat w (a.val + b.val))
  | .sub => some (wordOfNat w (a.val + 2 ^ w - b.val))
  | .mul => some (wordOfNat w (a.val * b.val))
  | .div => if b.val = 0 then none else some (wordOfNat w (a.val / b.val))
  | .rem => if b.val = 0 then none else some (wordOfNat w (a.val % b.val))
  | .bitAnd => some (wordOfNat w (a.val &&& b.val))
  | .bitOr => some (wordOfNat w (a.val ||| b.val))
  | .bitXor => some (wordOfNat w (a.val ^^^ b.val))
  | .shiftLeft => some (wordOfNat w (if b.val < w then a.val * 2 ^ b.val else 0))
  | .shiftRight => some (wordOfNat w (if b.val < w then a.val / 2 ^ b.val else 0))
  | .compare q => some (wordOfNat w (if q.test a b then 1 else 0))

/-- A fixed word-RAM program uses loads, stores, word operations, comparison branches, and a
halt marker. Loads and stores use a word operand for their data address. A comparison branch
spends one comparison step and takes one of two fixed code targets. -/
inductive Instruction (C : Config) where
  | load (dst : Fin C.registers) (address : Operand C)
  | store (address src : Operand C)
  | binary (op : BinaryOp) (dst : Fin C.registers) (a b : Operand C)
  | complement (dst : Fin C.registers) (a : Operand C)
  | branch (op : Comparison) (a b : Operand C) (ifTrue ifFalse : Nat)
  | halt

/-- Whether the current program counter points to a halt marker. An out-of-range counter
or a faulting operation is not a successful halt. -/
def halted {C : Config} (program : List (Instruction C)) (s : State C) : Bool :=
  match program[s.pc]? with
  | some .halt => true
  | _ => false

/-- Execute one charged word-RAM step. A load reads one data cell and updates a scratch
register; a store writes one cell. Word operations and comparisons use no data cells. Non-branch
instructions advance the counter by one. A halt marker, invalid program counter, invalid data
address, or zero divisor has no successor; only the marker is a successful halt. -/
def step {C : Config} (program : List (Instruction C)) (s : State C) : Option (State C) :=
  match program[s.pc]? with
  | none | some .halt => none
  | some (.load dst addr) =>
      (C.index? (addr.value s)).map fun i =>
        { s with pc := s.pc + 1, regs := Function.update s.regs dst (s.memory i) }
  | some (.store addr src) =>
      (C.index? (addr.value s)).map fun i =>
        { s with pc := s.pc + 1, memory := Function.update s.memory i (src.value s) }
  | some (.binary op dst a b) =>
      (op.eval (a.value s) (b.value s)).map fun v =>
        { s with pc := s.pc + 1, regs := Function.update s.regs dst v }
  | some (.complement dst a) =>
      let v := wordOfNat C.width ((2 ^ C.width - 1) ^^^ (a.value s).val)
      some { s with pc := s.pc + 1, regs := Function.update s.regs dst v }
  | some (.branch op a b yes no) =>
      some { s with pc := if op.test (a.value s) (b.value s) then yes else no }

/-- Execute exactly `steps` unit-cost instructions, returning `none` if that many successful
steps are impossible. Reaching the halt marker does not add a step or permit padding. -/
def runFor {C : Config} (program : List (Instruction C)) : Nat → State C → Option (State C)
  | 0, s => some s
  | n + 1, s => (step program s).bind (runFor program n)

/-- The running time is `n` when the machine makes exactly `n` successful steps from the
initial state and then reaches the halt marker. This is not interpreter time or bit complexity. -/
def RunningTime {C : Config} (program : List (Instruction C)) (s : State C) (n : Nat) : Prop :=
  ∃ finish, runFor program n s = some finish ∧ halted program finish = true

/-- A width family is logarithmic if it is eventually at most a constant times `log₂ n`.
The natural floor `Nat.log2` is used for `n ≥ 2`; this gives the usual `O(log n)` regime,
separate from the lower bound required to address the data memory. -/
def LogarithmicWordSize (width : Nat → Nat) : Prop :=
  ∃ c n₀ : Nat, 2 ≤ n₀ ∧ ∀ n, n₀ ≤ n → width n ≤ c * Nat.log2 n

end Cslib.WordRAM
