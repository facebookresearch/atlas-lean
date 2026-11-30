/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.ComputerScience.PopekGoldberg

/-!
# Popek-Goldberg virtualization requirements (tests)

Concrete deciding checks for the address rule, visible memory,
the trap shape, and the window construction statement.
-/

@[expose] public section

namespace PopekGoldberg.Tests

/-- Test relocation/bounds: reloc 3, bound 2, memory size 8. -/
def testReloc : RelocBounds 8 := ⟨⟨3, by decide⟩, ⟨2, by decide⟩⟩

/-- Wide-window relocation/bounds: reloc 6, bound 5, memory size 8. -/
def testRelocWide : RelocBounds 8 := ⟨⟨6, by decide⟩, ⟨5, by decide⟩⟩

/-- The bound cell itself is valid when physically in range. -/
theorem addrOk_holds : AddressOk 8 testReloc 2 := by decide

/-- One past the bound traps. -/
theorem addrOk_next_fails : ¬ AddressOk 8 testReloc 3 := by decide

/-- The physical edge `a + l = q` traps. -/
theorem addrOk_phys_fails : ¬ AddressOk 8 testReloc 5 := by decide

/-- Physical failure with the bound itself satisfied. -/
theorem addrOk_wide_phys_fails : ¬ AddressOk 8 testRelocWide 2 := by decide

/-- Words exist for the test machine. -/
theorem hw4 : 0 < 4 := by decide

/-- Test store: cell `c` holds `(c + 1) % 4`. -/
def testStore : Fin 8 → Fin 4 := fun c => ⟨(c.val + 1) % 4, by omega⟩

/-- Test state: user mode with the test relocation/bounds. -/
def testState : MachineState 8 4 :=
  ⟨testStore, ⟨.user, ⟨0, by decide⟩, testReloc⟩⟩

/-- Inside the window, visible memory reads the relocated cell. -/
theorem visMem_inside : VisibleMem 8 4 hw4 testState 1 = ⟨1, by decide⟩ := by
  decide

/-- Outside the window, visible memory is the default word. -/
theorem visMem_outside : VisibleMem 8 4 hw4 testState 5 = ⟨0, hw4⟩ := by
  decide

/-- Toy one-instruction machine for the trap-shape test. -/
inductive ToyInstr where
  | trap

/-- Toy codec: program counter modulo 4. -/
def toyEncode {q : Nat} (p : PSW q) : Fin 4 := ⟨p.pc.val % 4, by omega⟩

/-- Toy codec: supervisor entry whose mode reads the input word parity. -/
def toyDecode {q : Nat} (f : Fin 4) (hq : 2 ≤ q) : PSW q :=
  let mode : Mode := if f.val % 2 = 0 then .supervisor else .user
  ⟨mode, ⟨1, by omega⟩, ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩

/-- Toy step: exactly the cell-0/cell-1 trap transfer. -/
def toyStep {q : Nat} (_i : ToyInstr) (s : MachineState q 4) :
    MachineState q 4 :=
  if h : 2 ≤ q then
    ⟨Function.update s.store ⟨0, by omega⟩ (toyEncode s.psw),
      toyDecode (s.store ⟨1, by omega⟩) h⟩
  else s

/-- The test machine has a trap vector. -/
theorem hq8 : 2 ≤ 8 := by decide

/-- Toy decoder at the test size. -/
def toyDecode8 : Fin 4 → PSW 8 := fun f => toyDecode f hq8

/-- The toy step realizes the trap shape on every state. -/
theorem toy_traps (s : MachineState 8 4) :
    TrapsAt 8 4 hq8 ToyInstr toyStep toyEncode toyDecode8 .trap s := by
  simp only [TrapsAt, toyStep, dite_eq_left hq8]
  refine ⟨Function.update_self _ _ _, rfl, ?_⟩
  intro c hc
  have hne : c ≠ ⟨0, by omega⟩ := fun he => hc (congrArg Fin.val he)
  exact Function.update_of_ne hne _ _

/-- Bad step: writes cell 2 instead of performing the transfer. -/
def toyStepBad {q : Nat} (_i : ToyInstr) (s : MachineState q 4) :
    MachineState q 4 :=
  if _h : 2 < q then
    ⟨Function.update s.store ⟨2, by omega⟩ ⟨1, by decide⟩, s.psw⟩
  else s

/-- Bad-step prestate: all-zero store in user mode. -/
def sBad : MachineState 8 4 :=
  ⟨fun _ => ⟨0, by decide⟩, ⟨.user, ⟨0, by decide⟩, testReloc⟩⟩

/-- The bad step is not a trap: it clobbers a preserved cell. -/
theorem toy_not_traps :
    ¬ TrapsAt 8 4 hq8 ToyInstr toyStepBad toyEncode toyDecode8 .trap
      sBad := by
  simp only [TrapsAt, toyStepBad, dite_eq_left (show 2 < 8 by decide)]
  rintro ⟨-, -, hpres⟩
  have h2 := hpres ⟨2, by decide⟩ (by decide)
  simp only [Function.update_self, sBad] at h2
  exact absurd h2 (by decide)

/-- Smoke check: The window construction theorem has the expected statement form. -/
example (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW
      decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hDispTable : DispatcherTableExpressible q w hq Instr step encodePSW
      decodePSW)
    (hAlloc : AllocatorExpressible q w Instr step)
    (hReturn : ReturnExpressible q w Instr step encodePSW)
    (hSensSubsetPriv : ∀ (i : Instr),
      Sensitive q w hq hw Instr step MemTrap i →
        Privileged q w hq Instr step MemTrap encodePSW decodePSW i)
    : ExistsWindowVMM q w hq hw Instr step MemTrap encodePSW decodePSW :=
  popek_goldberg_window_construction q w hq hw hRoom Instr step MemTrap encodePSW
    decodePSW hCodec hTrap hLocal hDispTable hAlloc hReturn hSensSubsetPriv

end PopekGoldberg.Tests
