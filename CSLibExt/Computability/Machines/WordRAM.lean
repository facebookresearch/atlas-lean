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

A machine has a statically sized resident data memory of words, indexed by in-range words.
A load or store accesses one data cell. Arithmetic and comparisons use immediate operands or a
separate bank of writable scratch registers. The data-slot bound does not charge those registers.
For a family with fixed scratch, its register bank must be constant independently of input size;
otherwise account for the bank separately. No family-level scratch restriction is enforced here.
Time counts abstract machine steps, not time spent evaluating Lean code.

Sources: E. Demaine, *6.851: Advanced Data Structures*, Lecture 11, §§2.1–2.2 (word-addressable
memory, primitives and unit costs); V. Vassilevska Williams, *On some fine-grained questions in
algorithms and complexity*, ICM 2018, §1 (the logarithmic word-size regime), as cited by the
ATLAS word-RAM article. Unsigned operations, the separate scratch bank, fault and halt behavior,
and charging only successful transitions are conventions of this formalization. It does not
replace ATLAS's unbounded register RAM.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.WordRAM

/-- The `w`-bit words of the word-RAM model (Demaine, *6.851*, Lecture 11, §§2.1–2.2), here
represented by unsigned integers below `2^w`. This type allows `w = 0`: its only word is zero. -/
abbrev Word (w : Nat) := Fin (2 ^ w)

/-- In the unsigned representation used here, keep the low `w` bits of a natural number by
reducing modulo `2^w`. At width zero the result is zero. -/
def wordOfNat (w x : Nat) : Word w :=
  ⟨x % 2 ^ w, Nat.mod_lt _ (pow_pos (by decide : 0 < (2 : Nat)) w)⟩

/-- A positive word width and `cells` resident data slots. The addressability condition
`cells ≤ 2^width` corresponds to `width ≥ log₂ cells` for positive `cells` (Demaine,
*6.851*, Lecture 11, §§2.1–2.2). The separately sized writable scratch bank is excluded from
that bound. Each configuration fixes the bank size. A family using fixed scratch must choose
its size independently of input size, or account for the bank separately; `Config` does not
impose any restriction on how that size varies across configurations. -/
structure Config where
  width : Nat
  cells : Nat
  registers : Nat
  width_pos : 0 < width
  addressable : cells ≤ 2 ^ width

/-- Encode a valid resident data-cell index as a word of the positive configured width. Every
data slot has such a word address by the addressability bound (Demaine, *6.851*, Lecture 11,
§§2.1–2.2). -/
def Config.address (C : Config) (i : Fin C.cells) : Word C.width :=
  ⟨i.val, i.isLt.trans_le C.addressable⟩

/-- Decode a word as a resident data-cell index when its unsigned value is in range (the word
address convention in Demaine, *6.851*, Lecture 11, §§2.1–2.2). This model returns `none` for
an out-of-range address rather than wrapping it into memory. -/
def Config.index? (C : Config) (addr : Word C.width) : Option (Fin C.cells) :=
  if h : addr.val < C.cells then some ⟨addr.val, h⟩ else none

/-- If `n` resident input words fit in the `C.cells` data slots, then `n ≤ 2^C.width`, the
input-address lower bound (Demaine, *6.851*, Lecture 11, §§2.1–2.2). Here `n` counts resident
input words, not input bits or scratch registers, and the theorem assumes the input fits. -/
theorem Config.input_fits (C : Config) {n : Nat} (h : n ≤ C.cells) : n ≤ 2 ^ C.width :=
  h.trans C.addressable

/-- A program counter indexing code and `C.cells` resident `C.width`-bit data words, as in the
word-addressable memory of Demaine (*6.851*, Lecture 11, §§2.1–2.2). This representation also
has a separate writable scratch bank of `C.registers` words, not charged to the data bound.
Fixed scratch across input sizes requires a family-level convention external to this type. -/
structure State (C : Config) where
  pc : Nat
  memory : Fin C.cells → Word C.width
  regs : Fin C.registers → Word C.width

/-- An immediate word or a named scratch register. This choice of operands lets word
operations take a step without an implicit data-memory access. -/
inductive Operand (C : Config) where
  | imm (word : Word C.width)
  | reg (r : Fin C.registers)

/-- Resolve an operand by returning its immediate word or the contents of its scratch register.
This local operation does not read a data cell. -/
def Operand.value {C : Config} (o : Operand C) (s : State C) : Word C.width :=
  match o with
  | .imm w => w
  | .reg r => s.regs r

/-- The equality, disequality and four order comparisons used here for word comparisons, one
of the primitive operations of Demaine's word-RAM model (*6.851*, Lecture 11, §§2.1–2.2). -/
inductive Comparison where
  | eq | ne | lt | le | gt | ge

/-- Evaluate the selected comparison on the two unsigned word values. The unsigned order is
this formalization's choice for the word-model comparison primitive. -/
def Comparison.test {w : Nat} (op : Comparison) (a b : Word w) : Bool :=
  match op with
  | .eq => decide (a.val = b.val)
  | .ne => decide (a.val ≠ b.val)
  | .lt => decide (a.val < b.val)
  | .le => decide (a.val ≤ b.val)
  | .gt => decide (b.val < a.val)
  | .ge => decide (b.val ≤ a.val)

/-- The fixed binary primitives: arithmetic, bitwise operations, shifts and comparisons,
following Demaine, *6.851*, Lecture 11, §§2.1–2.2. In this model comparisons return a word;
unary bit complementation is a separate instruction. -/
inductive BinaryOp where
  | add | sub | mul | div | rem
  | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  | compare (op : Comparison)

/-- Interpret the binary word primitives (Demaine, *6.851*, Lecture 11, §§2.1–2.2) using this
model's unsigned conventions. Addition, subtraction and multiplication wrap modulo `2^w`.
Quotient and remainder are undefined for divisor zero. Shifts zero-fill, producing zero if the
shift amount is at least `w`. A comparison encodes its Boolean result as one or zero modulo
`2^w`, so even true encodes as zero at width zero. The machine itself requires positive width. -/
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

/-- Word-addressed loads and stores, word operations and comparisons (Demaine, *6.851*,
Lecture 11, §§2.1–2.2). In this instruction syntax, a comparison branch spends one comparison
step and selects one of two fixed code targets. The separate halt marker is a local convention. -/
inductive Instruction (C : Config) where
  | load (dst : Fin C.registers) (address : Operand C)
  | store (address src : Operand C)
  | binary (op : BinaryOp) (dst : Fin C.registers) (a b : Operand C)
  | complement (dst : Fin C.registers) (a : Operand C)
  | branch (op : Comparison) (a b : Operand C) (ifTrue ifFalse : Nat)
  | halt

/-- In this model a successful halt is precisely a program counter pointing to a halt marker.
An out-of-range fetch or faulting operation does not count as halted. -/
def halted {C : Config} (program : List (Instruction C)) (s : State C) : Bool :=
  match program[s.pc]? with
  | some .halt => true
  | _ => false

/-- Execute one unit-cost operation, following the single-cell memory accesses and word
primitives of Demaine, *6.851*, Lecture 11, §§2.1–2.2. A load reads one data cell and changes
a scratch register; a store writes one cell. Word operations and comparisons access no data
cells. A successful non-branch instruction advances the counter by one; a branch chooses its
stated target. The local convention is that an invalid program counter, invalid address, zero
divisor or halt marker has no successor and is not charged. Only the marker is a successful
halt. -/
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

/-- Execute exactly the requested number of unit-cost steps. Zero steps returns the starting
state. If a halt or fault comes before all requested steps, this returns `none` in either case,
with no padding. Use `halted` at a returned state, or `RunningTime`, to distinguish successful
termination from a fault. Counting steps follows Demaine, *6.851*, Lecture 11, §§2.1–2.2;
the treatment of halt and fault is the convention of this model. -/
def runFor {C : Config} (program : List (Instruction C)) : Nat → State C → Option (State C)
  | 0, s => some s
  | n + 1, s => (step program s).bind (runFor program n)

/-- Count unit-cost steps (Demaine, *6.851*, Lecture 11, §§2.1–2.2) to successful termination.
Here the running time is `n` exactly when `n` successful steps end at the halt marker, which
is not itself charged. A fault does not have a running time in this sense. This is neither
interpreter time nor bit complexity. -/
def RunningTime {C : Config} (program : List (Instruction C)) (s : State C) (n : Nat) : Prop :=
  ∃ finish, runFor program n s = some finish ∧ halted program finish = true

/-- The eventual `O(log n)` upper bound on word width used in fine-grained complexity
(Vassilevska Williams, *On some fine-grained questions in algorithms and complexity*, §1).
Use the natural floor `Nat.log2` for `n ≥ 2`. This does not establish that input words fit in
memory, provide an addressability lower bound, or bound the scratch-bank size. -/
def LogarithmicWordSize (width : Nat → Nat) : Prop :=
  ∃ c n₀ : Nat, 2 ≤ n₀ ∧ ∀ n, n₀ ≤ n → width n ≤ c * Nat.log2 n

end Cslib.WordRAM
