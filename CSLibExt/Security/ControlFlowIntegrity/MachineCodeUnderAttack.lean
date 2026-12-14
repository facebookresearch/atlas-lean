/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Machine code under a memory-corrupting attacker

This module defines the machine of the formal study of control-flow integrity by Abadi, Budiu,
Erlingsson and Ligatti: its instructions (`Instruction`), its states (`State`, read through
`State.read`), the effect of an instruction (`execute`), the normal steps (`normalStep`) and
the attack steps (`attackStep`). `machineCodeUnderAttack` gives the program entry states and
the normal, attack and combined one-step relations of a program, as `MachineSemantics`. The
relations are defined by the formulas of its statement, so its four laws hold by `Iff.rfl`.

## References

* [M. Abadi, M. Budiu, Ú. Erlingsson and J. Ligatti, *Control-flow integrity: principles,
  implementations, and applications* (§§6.1–6.2.3, Figures 12–14)][abadi2007cfi].
-/

@[expose] public section

namespace Cslib.ControlFlowIntegrity

/-- The machine's ten instruction forms, with natural-number immediates `w` and registers in
`Fin 32`: `label w`, `add rd rs rt`, `addi rd rs w`, `movi rd w`, `bgt rs rt w`, `jd w`,
`jmp rs`, `ld rd rs w`, `st rd w rs` and `illegal`. -/
inductive Instruction where
  | label (w : ℕ)
  | add (rd rs rt : Fin 32)
  | addi (rd rs : Fin 32) (w : ℕ)
  | movi (rd : Fin 32) (w : ℕ)
  | bgt (rs rt : Fin 32) (w : ℕ)
  | jd (w : ℕ)
  | jmp (rs : Fin 32)
  | ld (rd rs : Fin 32) (w : ℕ)
  | st (rd : Fin 32) (w : ℕ) (rs : Fin 32)
  | illegal
  deriving DecidableEq

/-- A state for a nonempty program of length `n`: a code memory `code` on the addresses below
`n`, a data memory `data` on all remaining addresses, a register file `registers` assigning a
word to each of the 32 registers, and a program counter `pc`. Words and the program counter are
natural numbers. The program's entry address is zero; an arbitrary state need not be at the
entry. -/
structure State (n : ℕ+) where
  code : Fin n → ℕ
  data : {a : ℕ // (n : ℕ) ≤ a} → ℕ
  registers : Fin 32 → ℕ
  pc : ℕ

/-- Read a word from the combined code and data memory. Loads may read either part. -/
def State.read {n : ℕ+} (s : State n) (a : ℕ) : ℕ :=
  if h : a < (n : ℕ) then s.code ⟨a, h⟩
  else s.data ⟨a, Nat.le_of_not_gt h⟩

/-- The effect of instruction `i` on state `s`, or `none` when it has no successor; each case
changes only the components it names. `label w` adds one to `pc`. `add rd rs rt`,
`addi rd rs w` and `movi rd w` set register `rd` to `registers rs + registers rt`,
`registers rs + w` and `w` respectively, and add one to `pc`. `bgt rs rt w` sets `pc` to `w`
if `registers rt < registers rs`, and adds one to it otherwise. `jd w` sets `pc` to `w`, and
`jmp rs` sets it to `registers rs`. `ld rd rs w` sets register `rd` to
`s.read (registers rs + w)` and adds one to `pc`. If `n ≤ registers rd + w`, `st rd w rs` sets
the data word at address `registers rd + w` to `registers rs` and adds one to `pc`; otherwise,
with that address in code, it gives `none`. `illegal` gives `none`. The normal-step relation
separately checks instruction fetch and the successor counter. -/
def execute {n : ℕ+} (i : Instruction) (s : State n) : Option (State n) :=
  match i with
  | .label _ => some { s with pc := s.pc + 1 }
  | .add rd rs rt =>
      some { s with
        registers := Function.update s.registers rd (s.registers rs + s.registers rt)
        pc := s.pc + 1 }
  | .addi rd rs w =>
      some { s with
        registers := Function.update s.registers rd (s.registers rs + w)
        pc := s.pc + 1 }
  | .movi rd w =>
      some { s with
        registers := Function.update s.registers rd w
        pc := s.pc + 1 }
  | .bgt rs rt w =>
      some { s with pc := if s.registers rt < s.registers rs then w else s.pc + 1 }
  | .jd w => some { s with pc := w }
  | .jmp rs => some { s with pc := s.registers rs }
  | .ld rd rs w =>
      some { s with
        registers := Function.update s.registers rd (s.read (s.registers rs + w))
        pc := s.pc + 1 }
  | .st rd w rs =>
      if h : (n : ℕ) ≤ s.registers rd + w then
        some { s with
          data := Function.update s.data ⟨s.registers rd + w, h⟩ (s.registers rs)
          pc := s.pc + 1 }
      else none
  | .illegal => none

/-- Normal execution fetches and decodes code at the current counter, executes its effects,
and requires the next counter to remain in code. -/
def normalStep {n : ℕ+} (decode : ℕ → Instruction) (s t : State n) : Prop :=
  ∃ h : s.pc < (n : ℕ), execute (decode (s.code ⟨s.pc, h⟩)) s = some t ∧ t.pc < (n : ℕ)

/-- An attack preserves code, the counter and precisely registers zero through two.
There is no restriction on replacement data or registers three through thirty-one. -/
def attackStep {n : ℕ+} (s t : State n) : Prop :=
  t.code = s.code ∧ t.pc = s.pc ∧
    ∀ r : Fin 32, r.val < 3 → t.registers r = s.registers r

/-- Program entry states and the normal, attack and combined one-step relations. -/
structure MachineSemantics (n : ℕ+) where
  initial : State n → Prop
  normal : State n → State n → Prop
  attack : State n → State n → Prop
  next : State n → State n → Prop

/-- **Machine code under a memory-corrupting attacker.** For a positive program length and
an instruction decoder, entry states have counter zero, the normal and attack relations are
exactly `normalStep` and `attackStep`, and the next-state relation is their union.
Words are natural numbers; code
has domain `{0, …, n - 1}` with entry zero, and data has the complementary domain.
Normal steps have the ten instruction forms of `Instruction` and the effects of `execute`,
including loads from combined memory, stores only to data, no step for `illegal`, and a
successor counter in code. Attacks may occur at any time, arbitrarily replacing data and
registers three through thirty-one while preserving code, registers zero through two and
the counter. The decoder is a parameter because no particular word encoding is specified.

Source: M. Abadi, M. Budiu, Ú. Erlingsson and J. Ligatti,
*Control-flow integrity: principles, implementations, and applications*, ACM Transactions
on Information and System Security 13(1), 2009; February 2007 author version,
Sections 6.1–6.2.3 and Figures 13–14,
https://cseweb.ucsd.edu/~dstefan/cse127-winter19/papers/abadi:cfi.pdf. -/
def machineCodeUnderAttack (n : ℕ+) (decode : ℕ → Instruction) :
    {relations : MachineSemantics n //
      (∀ s : State n, relations.initial s ↔ s.pc = 0) ∧
      (∀ s t : State n, relations.normal s t ↔ normalStep decode s t) ∧
      (∀ s t : State n, relations.attack s t ↔ attackStep s t) ∧
      (∀ s t : State n,
        relations.next s t ↔ relations.normal s t ∨ relations.attack s t)} :=
  ⟨{ initial := fun s => s.pc = 0
     normal := normalStep decode
     attack := attackStep
     next := fun s t => normalStep decode s t ∨ attackStep s t },
    fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

-- The fields of `State` and `MachineSemantics` are described in their structures' docstrings.
attribute [nolint docBlame] State.code State.data State.registers State.pc
  MachineSemantics.initial MachineSemantics.normal MachineSemantics.attack MachineSemantics.next

end Cslib.ControlFlowIntegrity
