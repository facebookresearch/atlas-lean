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
20-bit bus. Segmented word transfers wrap the high-byte offset modulo 65536.
The separate `read16` and `write16` helpers transfer consecutive physical bytes.

It does not specify instruction decoding, execution, timing, devices or interrupt delivery.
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

/-- Architectural state containing general-purpose registers, segment registers,
the instruction pointer, status and control flags, and physical byte memory. -/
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

/-- Write a little-endian word at consecutive physical byte addresses, with 20-bit bus wrap.
This physical-memory helper does not implement 16-bit segment-offset wrap; `storeWord` does. -/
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

/-- Read a little-endian word using a segment register and offset. The high byte is
at offset `offset + 1` modulo 65536 in the same segment, with 20-bit physical bus wrap.

Source: Intel, 80386 Programmer's Reference Manual (1986), section 14.7,
"Operand crossing offset 0 or 65,535": the 8086 wraps operands modulo 65536. -/
def loadWord (st : State) (segment : Segment) (offset : Word) : Word :=
  BitVec.ofNat 16 ((st.memory (physical (st.segments segment) offset)).toNat +
    256 * (st.memory (physical (st.segments segment) (offset + 1))).toNat)

/-- Store a little-endian word using a segment register and offset. The high byte is
at offset `offset + 1` modulo 65536 in the same segment, with 20-bit physical bus wrap.

Source: Intel, 80386 Programmer's Reference Manual (1986), section 14.7,
"Operand crossing offset 0 or 65,535": the 8086 wraps operands modulo 65536. -/
def storeWord (st : State) (segment : Segment) (offset value : Word) : State :=
  setMemory st (storeByte
    (storeByte st.memory (physical (st.segments segment) offset) (BitVec.ofNat 8 value.toNat))
    (physical (st.segments segment) (offset + 1)) (BitVec.ofNat 8 (value.toNat / 256)))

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
