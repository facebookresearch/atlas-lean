/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Std

/-!
# Architectural state and physical word-memory operations

This independent 8086 model uses 16-bit registers, 20-bit physical addresses, little-endian
word transfers and explicit state updates. Segment:offset translation wraps on the physical
20-bit bus. Word transfers read consecutive physical bytes, including bus wrap.

It does not specify instruction decoding, execution, timing, devices or interrupt delivery.
Instruction/procedure contracts must account for any segment-boundary behavior they need.
Original formalization by jcguu95, separated from a Sector Lisp interpreter proof.
-/
@[expose] public section

namespace Cslib.Machines.Intel8086

/-- A 16-bit architectural word. -/
abbrev Word := BitVec 16
/-- An 8-bit physical memory byte. -/
abbrev Byte := BitVec 8
/-- A 20-bit physical bus address. -/
abbrev Address := BitVec 20
/-- Byte memory indexed by wrapped physical addresses. -/
abbrev Memory := Address → Byte

/-- Encoding order of the 8086 word-register fields. -/
inductive Reg where
  | ax | cx | dx | bx | sp | bp | si | di
  deriving DecidableEq, Repr

/-- The four segment-register names. -/
inductive Segment where
  | es | cs | ss | ds
  deriving DecidableEq, Repr

/-- The nine modeled architectural status and control flags. -/
structure Flags where
  carry : Bool
  parity : Bool
  auxiliary : Bool
  zero : Bool
  sign : Bool
  overflow : Bool
  direction : Bool
  interrupt : Bool
  trap : Bool
  deriving DecidableEq, Repr

/-- Architectural state; asynchronous interrupts and BIOS services require
explicit environment transitions, rather than hidden Lisp-level effects. -/
structure State where
  regs : Reg → Word
  segments : Segment → Word
  ip : Word
  flags : Flags
  memory : Memory

/-- 8086 segment:offset address with the physical 20-bit bus wrap. -/
def physical (segment offset : Word) : Address :=
  BitVec.ofNat 20 (16 * segment.toNat + offset.toNat)

/-- Read a little-endian word from two consecutive physical byte addresses. -/
def read16 (memory : Memory) (address : Address) : Word :=
  BitVec.ofNat 16 ((memory address).toNat + 256 * (memory (address + 1)).toNat)

/-- Write one physical byte and preserve every other address. -/
def storeByte (memory : Memory) (address : Address) (value : Byte) : Memory :=
  fun p => if p = address then value else memory p

/-- Little-endian word transfer at consecutive physical byte addresses, with physical bus wrap.
Instruction-specific segment-boundary obligations belong to procedure contracts. -/
def write16 (memory : Memory) (address : Address) (value : Word) : Memory :=
  storeByte (storeByte memory address (BitVec.ofNat 8 value.toNat))
    (address + 1) (BitVec.ofNat 8 (value.toNat / 256))

/-- Update exactly one general-purpose word register. -/
def setReg (st : State) (reg : Reg) (value : Word) : State :=
  {st with regs := fun r => if r = reg then value else st.regs r}

/-- Update the instruction pointer. -/
def setIp (st : State) (value : Word) : State := {st with ip := value}

/-- Replace physical memory. -/
def setMemory (st : State) (memory : Memory) : State := {st with memory := memory}

/-- Read a word using a selected segment register and offset. -/
def loadWord (st : State) (segment : Segment) (offset : Word) : Word :=
  read16 st.memory (physical (st.segments segment) offset)

/-- Store a word using a selected segment register and offset. -/
def storeWord (st : State) (segment : Segment) (offset value : Word) : State :=
  setMemory st (write16 st.memory (physical (st.segments segment) offset) value)

/-- The updated register contains the requested word. -/
theorem setReg_same (st : State) (r : Reg) (v : Word) : (setReg st r v).regs r = v := by
  simp [setReg]

/-- All other registers retain their values. -/
theorem setReg_other (st : State) (r q : Reg) (v : Word) (different : q ≠ r) :
    (setReg st r v).regs q = st.regs q := by simp [setReg, different]

/-- A register write preserves flags. -/
theorem setReg_flags (st : State) (r : Reg) (v : Word) : (setReg st r v).flags = st.flags := rfl

/-- A word store preserves flags. -/
theorem storeWord_flags (st : State) (segment : Segment) (offset value : Word) :
    (storeWord st segment offset value).flags = st.flags := rfl

/-- A word store preserves general-purpose registers. -/
theorem storeWord_regs (st : State) (segment : Segment) (offset value : Word) :
    (storeWord st segment offset value).regs = st.regs := rfl

/-- Segment zero translates the offset without adding a base. -/
theorem physical_zero (offset : Word) : physical 0 offset = BitVec.ofNat 20 offset.toNat := by
  simp [physical]

end Cslib.Machines.Intel8086
