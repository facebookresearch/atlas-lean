/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Popek-Goldberg machine model and a one-cell window VMM construction

Machine model of Popek and Goldberg, "Formal Requirements for Virtualizable
Third Generation Architectures", Communications of the ACM 17(7), July 1974,
pp. 412-421, and a restricted form of the sufficiency construction of their
Theorem 1: the monitor built here is shown equivalent only for guest states
supported in a one-cell window, one guest step at a time, comparing the host
PSW, the visible memory, and cell 1. The full equivalence property of
Theorem 1 (arbitrary guest memory, whole virtual state, runs of programs) is
not claimed.

Boundary convention (inclusive last-valid-offset): with relocation `l`,
bound `b`, and memory size `q`, a relative address `a` succeeds exactly when
`a ≤ b` and `a + l < q` (cell `E[a + l]`); it memory-traps when `a > b` or the
physical bound fails. So `a = b` is allowed when physically valid, `a = b + 1`
traps, and `a + l = q` traps. Full memory is `(l, b) = (0, q - 1)`. `AddressOk` defines the address
check used by `VisibleMem`. The instruction-level predicate `MemTrap` is supplied separately: the
model does not equate it with failure of a particular address check.
-/

@[expose] public section

namespace PopekGoldberg

/-- Processor mode: supervisor or user. -/
inductive Mode where
  | supervisor
  | user

/-- `Mode` is finite via equivalence with `Bool`. -/
instance : Fintype Mode :=
  Fintype.ofEquiv Bool
    { toFun := fun | true => .supervisor | false => .user
      invFun := fun | .supervisor => true | .user => false
      left_inv := fun | true => rfl | false => rfl
      right_inv := fun | .supervisor => rfl | .user => rfl }

/-- Relocation-bounds register: relocation `reloc` and bound `bound`. -/
structure RelocBounds (q : Nat) where
  reloc : Fin q
  bound : Fin q

/-- `RelocBounds` is finite. -/
instance (q : Nat) : Fintype (RelocBounds q) :=
  Fintype.ofEquiv (Fin q × Fin q)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun r => (r.reloc, r.bound)
      left_inv := fun p => by cases p; rfl
      right_inv := fun r => by cases r; rfl }

/-- Program status word: mode, relative program counter, relocation-bounds. -/
structure PSW (q : Nat) where
  mode : Mode
  pc : Fin q
  rel : RelocBounds q

/-- `PSW` is finite. -/
instance (q : Nat) : Fintype (PSW q) :=
  Fintype.ofEquiv (Mode × Fin q × RelocBounds q)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun s => (s.mode, s.pc, s.rel)
      left_inv := fun p => by cases p; rfl
      right_inv := fun s => by cases s; rfl }

/-- Machine state: executable storage plus the program status word. -/
structure MachineState (q w : Nat) where
  store : Fin q → Fin w
  psw : PSW q

/-- `MachineState` is finite: finiteness holds by construction. -/
instance (q w : Nat) : Fintype (MachineState q w) :=
  Fintype.ofEquiv ((Fin q → Fin w) × PSW q)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.store, s.psw)
      left_inv := fun p => by cases p; rfl
      right_inv := fun s => by cases s; rfl }

/-- Address rule for relocation-bounds register `r`: relative address `a` is valid when
`a ≤ r.bound` and `a + r.reloc < q`. -/
@[reducible]
def AddressOk (q : Nat) (r : RelocBounds q) (a : Nat) : Prop :=
  a ≤ (r.bound : Nat) ∧ a + (r.reloc : Nat) < q

/-- Accessible memory section: shifted cells where valid, `0` otherwise. -/
def VisibleMem (q w : Nat) (hw : 0 < w) (s : MachineState q w) (a : Nat) :
    Fin w :=
  if h : AddressOk q s.psw.rel a then
    s.store ⟨a + (s.psw.rel.reloc : Nat), h.2⟩
  else
    ⟨0, hw⟩

section Sensitivity

/-- Trap shape: cell 0 gets the old PSW, the new PSW comes from cell 1, and
every cell other than cell 0 is unchanged. The PSW-in-one-cell codec is
explicit data. -/
def TrapsAt (q w : Nat) (hq : 2 ≤ q) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (i : Instr) (s : MachineState q w) : Prop :=
  let s' := step i s
  s'.store ⟨0, by omega⟩ = encodePSW s.psw ∧
    s'.psw = decodePSW (s.store ⟨1, by omega⟩) ∧
    ∀ (c : Fin q), c.val ≠ 0 → s'.store c = s.store c

/-- Privileged instruction, on matched states: for every supervisor/user pair
with the same storage, program counter, and relocation-bounds register on
which the instruction does not memory-trap, it traps from the user state,
and from the supervisor state it does not trap unless that state already
held its own encoded PSW in cell 0. -/
def Privileged (q w : Nat) (hq : 2 ≤ q) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (i : Instr) : Prop :=
  ∀ (sSup sUser : MachineState q w),
    sSup.psw.mode = .supervisor →
    sUser.psw.mode = .user →
    sSup.store = sUser.store →
    sSup.psw.pc = sUser.psw.pc →
    sSup.psw.rel = sUser.psw.rel →
    ¬MemTrap i sSup →
    ¬MemTrap i sUser →
    TrapsAt q w hq Instr step encodePSW decodePSW i sUser ∧
      (¬TrapsAt q w hq Instr step encodePSW decodePSW i sSup ∨
        sSup.store ⟨0, by omega⟩ = encodePSW sSup.psw)

/-- Control sensitive: some non-memory-trapping execution changes the mode or
the relocation-bounds register. (The non-trapping clause matters: a
memory trap itself loads a new PSW.) -/
def ControlSensitive (q w : Nat) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop) (i : Instr) : Prop :=
  ∃ (s : MachineState q w),
    ¬MemTrap i s ∧
      ((step i s).psw.mode ≠ s.psw.mode ∨
        (step i s).psw.rel ≠ s.psw.rel)

/-- Behavior sensitive: relocation-shifted states execute differently.
    The shift is pinned by an explicit nonzero offset. Relative cell 1 is part
    of visible memory through the relocation register; physical cell 1 is
    deliberately not pinned across the shift, because an instruction whose behavior
    depends on the absolute trap-vector cell is location sensitive and must be
    detected by this comparison.
    The two states have the same bound, program counter, and visible memory
    (their modes may differ); neither execution memory-traps, and both keep
    their mode and relocation-bounds register. -/
def BehaviorSensitive (q w : Nat) (_hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop) (i : Instr) : Prop :=
  ∃ (d : Nat) (s t : MachineState q w),
    d ≠ 0 ∧
    s.psw.rel.bound = t.psw.rel.bound ∧
    (t.psw.rel.reloc : Nat) = (s.psw.rel.reloc : Nat) + d ∧
    VisibleMem q w hw s = VisibleMem q w hw t ∧
    s.psw.pc = t.psw.pc ∧
    (step i s).psw.mode = s.psw.mode ∧
    (step i s).psw.rel = s.psw.rel ∧
    (step i t).psw.mode = t.psw.mode ∧
    (step i t).psw.rel = t.psw.rel ∧
    ¬MemTrap i s ∧ ¬MemTrap i t ∧
    (VisibleMem q w hw (step i s) ≠ VisibleMem q w hw (step i t) ∨
      (step i s).psw.pc ≠ (step i t).psw.pc)

/-- Sensitive: control sensitive or behavior sensitive. -/
def Sensitive (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop) (i : Instr) : Prop :=
  ControlSensitive q w Instr step MemTrap i ∨
    BehaviorSensitive q w hq hw Instr step MemTrap i

/-- Innocuous: not sensitive. -/
def Innocuous (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop) (i : Instr) : Prop :=
  ¬Sensitive q w hq hw Instr step MemTrap i

end Sensitivity

/-- Step locality: all processor references are relocated, so the trap
mechanism may read physical cell 1 and, on a trap transfer, write cell 0;
otherwise storage outside the accessible section is neither read nor written,
and only the pre-step accessible cells' new values are determined by the
pre-step PSW, visible section, and cell 1.
The definition also determines, from the same data, whether the step memory-traps and, for a step
that does not, the next PSW. -/
def StepLocality (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q) : Prop :=
  (∀ (i : Instr) (s : MachineState q w),
    ¬MemTrap i s →
    ¬TrapsAt q w hq Instr step encodePSW decodePSW i s →
    ∀ (c : Fin q),
      (c.val < (s.psw.rel.reloc : Nat) ∨
        (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) < c.val) →
      (step i s).store c = s.store c) ∧
  ∀ (i : Instr) (s t : MachineState q w),
    s.psw = t.psw →
    VisibleMem q w hw s = VisibleMem q w hw t →
    s.store ⟨1, by omega⟩ = t.store ⟨1, by omega⟩ →
    (MemTrap i s ↔ MemTrap i t) ∧
    (¬MemTrap i s →
      ¬MemTrap i t →
      (step i s).psw = (step i t).psw ∧
      ∀ (c : Fin q),
        (s.psw.rel.reloc : Nat) ≤ c.val →
        c.val ≤ (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) →
        (step i s).store c = (step i t).store c)

/-- Fold `step` over an instruction list. -/
def RunSeq (Instr : Type) {q w : Nat}
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (prog : List Instr) (s : MachineState q w) : MachineState q w :=
  prog.foldl (fun t i => step i t) s

/-- Control program: dispatcher, allocator, one routine per instruction. -/
structure ControlProgram (Instr : Type) where
  dispatcher : List Instr
  allocator : List Instr
  routine : Instr → List Instr

/-- Window-supported guest states: the accessible section of the guest.

A guest state is in the VM-map domain when its entire accessible segment lies
in the first `vmCells` cells (bound below `vmCells`, relocation + bound below
`vmCells`) and its storage outside the relocation window holds the default
cell value: every physical cell strictly below `reloc`, or at or above
`reloc + bound + 1` (Nat arithmetic on physical indices below `q`), holds
`⟨0, hw⟩`. This is the paper's accessible section `E|r`: equivalence holds
modulo resources outside the window, which carry no guest information, and on
domain states visible memory reads exactly the supported window. -/
def WindowSupported (q w : Nat) (hw : 0 < w) (vmCells : Nat)
    (s : MachineState q w) : Prop :=
  (s.psw.rel.bound : Nat) < vmCells ∧
    (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) < vmCells ∧
    ∀ (c : Fin q),
      (c.val < (s.psw.rel.reloc : Nat) ∨
        (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) + 1 ≤ c.val) →
      s.store c = ⟨0, hw⟩

/-- Virtual-machine map with resource-qualified domain.

Placement parameters `cpCells` (control-program residence) and `vmCells` (VM
window) satisfy `cpCells + vmCells ≤ q`. The map is defined only on
window-supported guest states (entire accessible segment in the first
`vmCells` cells, default storage outside the window): equivalence modulo
resource availability. Programs needing more
than the window are outside the claim. The window is nonempty (`0 < vmCells`)
so the domain is nonempty.
The correspondence compares, per single guest step staying in the
window, only the host PSW, the visible memory, and cell 1; the virtual
PSW the guest believes in is not compared. The construction in
`popek_goldberg_window_construction` instantiates the window with a
single cell. -/
structure VMMap (q w : Nat) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (cp : ControlProgram Instr) where
  /-- Control-program residence cells. -/
  cpCells : Nat
  /-- VM window cells. -/
  vmCells : Nat
  /-- Placement fits in memory. -/
  placement : cpCells + vmCells ≤ q
  /-- Nonempty window, so the domain is nonempty. -/
  windowPos : 0 < vmCells
  /-- Positive residence, so the window stays below full memory. -/
  cpPos : 0 < cpCells
  /-- Cell values exist, for the default window-exterior value. -/
  hw : 0 < w
  /-- State map on window-supported guest states. -/
  toHost : { s : MachineState q w // WindowSupported q w hw vmCells s } →
    MachineState q w
  /-- Injective on the domain. -/
  inj : Function.Injective toHost
  /-- Instruction correspondence. -/
  seqCorr : Instr → List Instr
  /-- Domain-relative commutation on the non-trapping direct-execution path:
  steps leaving the domain are the resource/halt boundary and are
  unconstrained. Control-program scratch cells (trap save, allocator/return
  inputs, mode flag) are not compared directly. -/
  commute : ∀ (i : Instr) (s : MachineState q w)
    (h : WindowSupported q w hw vmCells s)
    (h' : WindowSupported q w hw vmCells (step i s)),
    ¬MemTrap i s →
    (toHost ⟨step i s, h'⟩).psw =
      (RunSeq Instr step (seqCorr i) (toHost ⟨s, h⟩)).psw ∧
    VisibleMem q w hw (toHost ⟨step i s, h'⟩) =
      VisibleMem q w hw (RunSeq Instr step (seqCorr i) (toHost ⟨s, h⟩)) ∧
    (toHost ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
      (RunSeq Instr step (seqCorr i) (toHost ⟨s, h⟩)).store ⟨1, by omega⟩
  /-- Trap reflection at guest instruction boundaries, when the post-step state stays in
  the window: a memory-trapping
  guest step is reflected through the control program's dispatcher, and the
  host image traps as well. The paper compares executions at instruction
  boundaries after control-program intervention reflects the trap.
  Control-program scratch cells (trap save, allocator/return inputs, mode
  flag) are not compared directly. -/
  commuteTrap : ∀ (i : Instr) (s : MachineState q w)
    (h : WindowSupported q w hw vmCells s)
    (h' : WindowSupported q w hw vmCells (step i s)),
    MemTrap i s →
    MemTrap i (toHost ⟨s, h⟩) ∧
    (toHost ⟨step i s, h'⟩).psw =
      (RunSeq Instr step cp.dispatcher (step i (toHost ⟨s, h⟩))).psw ∧
    VisibleMem q w hw (toHost ⟨step i s, h'⟩) =
      VisibleMem q w hw (RunSeq Instr step cp.dispatcher (step i (toHost ⟨s, h⟩))) ∧
    (toHost ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
      (RunSeq Instr step cp.dispatcher (step i (toHost ⟨s, h⟩))).store ⟨1, by omega⟩

/-- Efficiency: innocuous instructions run directly, without intervention. -/
def Efficiency (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (cp : ControlProgram Instr) : Prop :=
  ∀ (i : Instr), Innocuous q w hq hw Instr step MemTrap i → cp.routine i = [i]

/-- Resource control: the allocator is nonempty, and every control-sensitive
instruction (mode changes included) traps from every user-mode state and runs
the allocator. -/
def ResourceControl (q w : Nat) (hq : 2 ≤ q) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (cp : ControlProgram Instr) : Prop :=
  cp.allocator ≠ [] ∧
    ∀ (i : Instr), ControlSensitive q w Instr step MemTrap i →
      ∀ (s : MachineState q w), s.psw.mode = .user →
        TrapsAt q w hq Instr step encodePSW decodePSW i s ∧
          ∃ (pre post : List Instr),
            cp.routine i = pre ++ cp.allocator ++ post

/-- Window equivalence: window-supported guest states run as user code
through the injective map. Its first component identifies the map's instruction correspondence
with the control program's routine table, which is what ties `Efficiency` to direct execution.
Every host image is in user mode with cell 1
holding the shared supervisor entry encoding. This is weaker than the
equivalence property of Popek and Goldberg's Theorem 1: it is
single-step, restricted to the window, and compares only the host PSW,
visible memory, and cell 1 (see `VMMap`). -/
def WindowEquivalence (q w : Nat) (hq : 2 ≤ q) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (entryPSW : PSW q)
    (cp : ControlProgram Instr) : Prop :=
  ∃ (vm : VMMap q w Instr step MemTrap cp),
    (∀ (i : Instr), cp.routine i = vm.seqCorr i) ∧
      (∀ (t : { s : MachineState q w // WindowSupported q w vm.hw vm.vmCells s }),
        (vm.toHost t).psw.mode = .user) ∧
      ∀ (t : { s : MachineState q w // WindowSupported q w vm.hw vm.vmCells s }),
        (vm.toHost t).store ⟨1, by omega⟩ = encodePSW entryPSW

/-- Every prefix of `prog` run from `s` stays in supervisor mode
(including the full run: allocator does not return). -/
def AllPrefixesSupervisor (Instr : Type) {q w : Nat}
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (prog : List Instr) (s : MachineState q w) : Prop :=
  ∀ (pre suf : List Instr), prog = pre ++ suf →
    (RunSeq Instr step pre s).psw.mode = .supervisor

/-- Every proper prefix of `prog` run from `s` stays in supervisor mode;
the final state is the guest-boundary image and may be user mode. -/
def ProperPrefixesSupervisor (Instr : Type) {q w : Nat}
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (prog : List Instr) (s : MachineState q w) : Prop :=
  ∀ (pre suf : List Instr), prog = pre ++ suf → suf ≠ [] →
    (RunSeq Instr step pre s).psw.mode = .supervisor

/-- The control program's own execution is prefix-wise in supervisor mode:
from a VMM-present trap landing on the shared entry PSW (via the codec
round-trip law), the allocator run keeps every prefix in supervisor mode
(it does not return to the guest); the dispatcher run keeps every proper
prefix there, its final state the return boundary, as does each routine's
remaining control-program tail, ending at the guest boundary. A routine's
first instruction is the guest instruction whose trap enters the routine, so
supervisor-mode prefix hygiene from a landing applies to the routine's
remaining control-program tail. -/
def SupervisorExecution (q w : Nat) (hq : 2 ≤ q) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q) (cp : ControlProgram Instr) : Prop :=
  (∀ p, decodePSW (encodePSW p) = p) →
    ∀ (i : Instr) (s : MachineState q w),
      s.store ⟨1, by omega⟩ = encodePSW entryPSW →
      TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW ∧
          (step i s).psw.mode = .supervisor ∧
            ProperPrefixesSupervisor Instr step cp.dispatcher (step i s) ∧
              AllPrefixesSupervisor Instr step cp.allocator (step i s) ∧
                ∀ (j : Instr),
                  ProperPrefixesSupervisor Instr step ((cp.routine j).drop 1) (step i s)

/-- Dispatcher entry through the shared trap PSW: cell 1 holds the shared
supervisor entry encoding, traps land on the entry PSW (via the codec law)
at the dispatcher entry, and the dispatcher run keeps proper prefixes in
supervisor mode with a final user-mode return. -/
def DispatcherTrapEntry (q w : Nat) (hq : 2 ≤ q) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q) (cp : ControlProgram Instr) : Prop :=
  (∀ p, decodePSW (encodePSW p) = p) →
    ∃ (entry : Fin q), entryPSW.pc = entry ∧
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
          (step i s).psw = entryPSW ∧
            (step i s).psw.pc = entry ∧
              ProperPrefixesSupervisor Instr step cp.dispatcher (step i s) ∧
                (RunSeq Instr step cp.dispatcher (step i s)).psw.mode = .user

/-- Window virtual machine monitor: efficiency, resource control, and window
equivalence (see `WindowEquivalence` for its limits), with one shared
supervisor entry PSW threading the VM-image trap vector, supervisor
execution, and dispatcher trap entry. -/
def IsWindowVMM (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (cp : ControlProgram Instr) : Prop :=
  ∃ (entryPSW : PSW q), entryPSW.mode = .supervisor ∧
    Efficiency q w hq hw Instr step MemTrap cp ∧
      ResourceControl q w hq Instr step MemTrap encodePSW decodePSW cp ∧
        WindowEquivalence q w hq Instr step MemTrap encodePSW entryPSW cp ∧
          SupervisorExecution q w hq Instr step encodePSW decodePSW entryPSW cp ∧
            DispatcherTrapEntry q w hq Instr step encodePSW decodePSW entryPSW cp

/-- Existence of a window virtual machine monitor (`IsWindowVMM`) for the
machine. -/
def ExistsWindowVMM (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q) : Prop :=
  ∃ (cp : ControlProgram Instr),
    IsWindowVMM q w hq hw Instr step MemTrap encodePSW decodePSW cp

/-- Trap discipline: every memory trap realizes the cell-0/cell-1 shape.
    `MemTrap` is the machine's address-development memory-trap predicate,
    supplied abstractly at this level because the abstract step function does
    not expose per-instruction memory accesses; nothing in this file ties it to the
    `AddressOk` rule (which enters only `VisibleMem`); it is constrained abstractly
    by `TrapCellDiscipline`.
    Address development and bounds checking do not depend on mode (the
    relocation-bounds register is always active), so matched states
    memory-trap together. Developed addresses come from the accessible section
    through the always-active relocation register, so memory trapping is invariant
    under relocating the section for windows that fit in memory (relocation +
    bound below `q`), where the physical half of the address rule is then
    relocation-independent. -/
def TrapCellDiscipline (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q) : Prop :=
  (∀ (i : Instr) (s : MachineState q w),
    MemTrap i s → TrapsAt q w hq Instr step encodePSW decodePSW i s) ∧
  (∀ (i : Instr) (s t : MachineState q w),
    s.psw.mode = t.psw.mode →
    s.psw.pc = t.psw.pc →
    s.psw.rel.bound = t.psw.rel.bound →
    (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) < q →
    (t.psw.rel.reloc : Nat) + (t.psw.rel.bound : Nat) < q →
    VisibleMem q w hw s = VisibleMem q w hw t →
    (MemTrap i s ↔ MemTrap i t)) ∧
  ∀ (i : Instr) (sSup sUser : MachineState q w),
    sSup.psw.mode = .supervisor →
    sUser.psw.mode = .user →
    sSup.store = sUser.store →
    sSup.psw.pc = sUser.psw.pc →
    sSup.psw.rel = sUser.psw.rel →
    (MemTrap i sSup ↔ MemTrap i sUser)

/-- There is a shared full-memory supervisor entry, traps through its encoding
land there under the codec law, and finite table lookup over a list of input
cells can copy the resulting word to any chosen output cell by a nonempty sequence that keeps
the relocation-bounds register and stays in supervisor mode; the control program builds its
dispatcher and interpretive routines by composing these copies with allocator and return.
The copies are required only from states whose relocation-bounds register is the full-memory one. -/
def DispatcherTableExpressible (q w : Nat) (hq : 2 ≤ q) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q) : Prop :=
  ∃ (entryPSW : PSW q),
    entryPSW.mode = .supervisor ∧
    (entryPSW.rel.reloc : Nat) = 0 ∧
    (entryPSW.rel.bound : Nat) = q - 1 ∧
    ((∀ p, decodePSW (encodePSW p) = p) →
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW) ∧
    ∀ (inputs : List (Fin q)) (f : List (Fin w) → Fin w) (cOut : Fin q),
      ∃ (copy : List Instr),
        copy ≠ [] ∧
        ∀ (s : MachineState q w),
          s.psw.mode = .supervisor →
          s.psw.rel = entryPSW.rel →
          (RunSeq Instr step copy s).store cOut =
            f (inputs.map s.store) ∧
          (∀ (c : Fin q), c ≠ cOut →
            (RunSeq Instr step copy s).store c = s.store c) ∧
          (RunSeq Instr step copy s).psw.rel = s.psw.rel ∧
          (RunSeq Instr step copy s).psw.mode = .supervisor ∧
          ProperPrefixesSupervisor Instr step copy s

/-- The allocator is expressible in input form: some nonempty sequence with
a non-trap input cell and a relocation-bounds encoding installs, for every
target `r` and every supervisor-mode state, `r` from the encoded input while
staying in supervisor mode, leaving storage (in particular the trap vector)
intact. A NOP allocator choosing a prestate fails. -/
def AllocatorExpressible (q w : Nat) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w) : Prop :=
  ∃ (allocator : List Instr) (cIn : Fin q) (encodeReloc : RelocBounds q → Fin w),
    allocator ≠ [] ∧
      cIn.val ≠ 0 ∧ cIn.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        AllPrefixesSupervisor Instr step allocator s) ∧
      ∀ (r : RelocBounds q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step allocator
          ⟨Function.update s.store cIn (encodeReloc r), s.psw⟩).psw.rel = r ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cIn (encodeReloc r), s.psw⟩).psw.mode =
          .supervisor ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cIn (encodeReloc r), s.psw⟩).store =
          Function.update s.store cIn (encodeReloc r)

/-- The return is expressible in input form: some nonempty sequence with
a non-trap input cell installs, for every target `p` and every supervisor-mode
state, `p` from the encoded input, leaving storage (in particular the trap
vector) intact. A supervisor-locked machine fails.
Proper prefixes of the sequence stay in supervisor mode. -/
def ReturnExpressible (q w : Nat) (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (encodePSW : PSW q → Fin w) : Prop :=
  ∃ (retSeq : List Instr) (cIn : Fin q),
    retSeq ≠ [] ∧
      cIn.val ≠ 0 ∧ cIn.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        ProperPrefixesSupervisor Instr step retSeq s) ∧
      ∀ (p : PSW q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cIn (encodePSW p), s.psw⟩).psw = p ∧
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cIn (encodePSW p), s.psw⟩).store =
          Function.update s.store cIn (encodePSW p)

/-- Window cell choice: first of `5`, `4`, `3`, `2` differing from both inputs. -/
private def pickWindow (q : Nat) (hRoom : 6 ≤ q) (cA cR : Fin q) : Fin q :=
  let c5 : Fin q := ⟨5, by omega⟩
  let c4 : Fin q := ⟨4, by omega⟩
  let c3 : Fin q := ⟨3, by omega⟩
  let c2 : Fin q := ⟨2, by omega⟩
  if c5 ≠ cA ∧ c5 ≠ cR then c5
  else if c4 ≠ cA ∧ c4 ≠ cR then c4
  else if c3 ≠ cA ∧ c3 ≠ cR then c3
  else c2

/-- Flag cell choice: first of `2`, `3`, `4`, `5` differing from both inputs
    and the window cell. -/
private def pickFlag (q : Nat) (hRoom : 6 ≤ q) (cA cR : Fin q) : Fin q :=
  let w := pickWindow q hRoom cA cR
  let c2 : Fin q := ⟨2, by omega⟩
  let c3 : Fin q := ⟨3, by omega⟩
  let c4 : Fin q := ⟨4, by omega⟩
  let c5 : Fin q := ⟨5, by omega⟩
  if c2 ≠ cA ∧ c2 ≠ cR ∧ c2 ≠ w then c2
  else if c3 ≠ cA ∧ c3 ≠ cR ∧ c3 ≠ w then c3
  else if c4 ≠ cA ∧ c4 ≠ cR ∧ c4 ≠ w then c4
  else c5

/-- Host image for the one-cell domain: user mode, same pc, window relocation,
    guest bound; cell 1 entry code, window guest cell0, flag encoded guest PSW.
    Updates apply cell 1, then window, then flag, so each is correct when the
    three cells are pairwise distinct. -/
private def mkToHost (q w : Nat) (hw : 0 < w) (hq : 2 ≤ q)
    (entryPSW : PSW q) (encodePSW : PSW q → Fin w)
    (cFlag cWin : Fin q) (t : { s : MachineState q w //
      WindowSupported q w hw 1 s }) : MachineState q w :=
  let s := t.val
  let psw : PSW q := ⟨.user, s.psw.pc, ⟨cWin, s.psw.rel.bound⟩⟩
  let base : Fin q → Fin w := fun _ => ⟨0, hw⟩
  let s1 := Function.update base ⟨1, by omega⟩ (encodePSW entryPSW)
  let s2 := Function.update s1 cWin (s.store ⟨0, by omega⟩)
  let s3 := Function.update s2 cFlag (encodePSW s.psw)
  ⟨s3, psw⟩

/-- Interpretive routine: direct `[i]`, or trap-and-emulate with copies,
    allocator, and return. -/
private def mkRoutine (Instr : Type) (i : Instr)
    (copyBefore copyAfter : Instr → List Instr)
    (allocator retSeq : List Instr) (sensitive : Bool) : List Instr :=
  match sensitive with
  | true => [i] ++ copyBefore i ++ allocator ++ copyAfter i ++ retSeq
  | false => [i]

/-- Dispatcher: copies around allocator and return. -/
private def mkDispatcher (Instr : Type)
    (copyDispBefore copyDispAfter allocator retSeq : List Instr) :
    List Instr :=
  copyDispBefore ++ allocator ++ copyDispAfter ++ retSeq

/-- Control program from a classifier and copy lists. -/
private def mkControl (Instr : Type) (classify : Instr → Bool)
    (copyBefore copyAfter : Instr → List Instr)
    (copyDispBefore copyDispAfter allocator retSeq : List Instr) :
    ControlProgram Instr :=
  { dispatcher :=
      mkDispatcher Instr copyDispBefore copyDispAfter allocator retSeq
    allocator := allocator
    routine := fun i =>
      mkRoutine Instr i copyBefore copyAfter allocator retSeq (classify i) }

/-- Flag word: word-list position 0 (encoded guest PSW), default `0`. -/
private def readFlagWord (w : Nat) (hw : 0 < w) (words : List (Fin w)) :
    Fin w :=
  words.getD 0 ⟨0, hw⟩

/-- Window word: word-list position 1 (guest cell0), default `0`. -/
private def readWindowWord (w : Nat) (hw : 0 < w) (words : List (Fin w)) :
    Fin w :=
  words.getD 1 ⟨0, hw⟩

/-- Rebuilt guest: decoded flag PSW, cell0 window word, other cells default. -/
private def rebuildGuest (q w : Nat) (hw : 0 < w) (hq : 2 ≤ q)
    (decodePSW : Fin w → PSW q) (words : List (Fin w)) :
    MachineState q w :=
  ⟨Function.update (fun _ => ⟨0, hw⟩) ⟨0, by omega⟩
    (readWindowWord w hw words),
    decodePSW (readFlagWord w hw words)⟩

/-- Emulated trap transfer on a rebuilt guest. -/
private def emuTrap (q w : Nat) (hq : 2 ≤ q)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (g : MachineState q w) : MachineState q w :=
  ⟨Function.update g.store ⟨0, by omega⟩ (encodePSW g.psw),
    decodePSW (g.store ⟨1, by omega⟩)⟩

/-- Why true: `hClassify` makes every innocuous routine definitionally `[i]`. -/
private theorem pgb_direct_gap_efficiency (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (classify : Instr → Bool)
    (hClassify : ∀ (i : Instr),
      Innocuous q w hq hw Instr step MemTrap i → classify i = false)
    (copyBefore copyAfter : Instr → List Instr)
    (copyDispBefore copyDispAfter allocator retSeq : List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : Efficiency q w hq hw Instr step MemTrap
        (mkControl Instr classify copyBefore copyAfter copyDispBefore
          copyDispAfter allocator retSeq) := by
  intro i hi
  have hc := hClassify i hi
  have _ := entryPSW
  have _ := hCells
  have _ := hDistinct
  have _ := hCodec
  have _ := hTrap
  have _ := hLocal
  simp only [mkControl, mkRoutine, hc]

/-- Why true: `hCodec` and `hDistinct` replay guest PSW, pc, bound, cell0. -/
private theorem pgb_direct_gap_injective (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (classify : Instr → Bool)
    (hClassify : ∀ (i : Instr),
      Innocuous q w hq hw Instr step MemTrap i → classify i = false)
    (copyBefore copyAfter : Instr → List Instr)
    (copyDispBefore copyDispAfter allocator retSeq : List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : Function.Injective
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin) := by
  intro t1 t2 hEq
  have _ := hCells
  have _ := hClassify
  have _ := copyBefore
  have _ := copyAfter
  have _ := copyDispBefore
  have _ := copyDispAfter
  have _ := allocator
  have _ := retSeq
  have _ := hTrap
  have _ := hLocal
  obtain ⟨s1, h1⟩ := t1
  obtain ⟨s2, h2⟩ := t2
  have hWNe : cWin ≠ cFlag := Ne.symm hDistinct.2.2.2.2.1
  have hUpdNe : ∀ (f : Fin q → Fin w) (u l : Fin q) (v : Fin w),
      l ≠ u → Function.update f u v l = f l := by
    intro f u l v h
    unfold Function.update
    rw [dite_eq_right h]
  have hMkStore : ∀ (s : MachineState q w) (h : WindowSupported q w hw 1 s),
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩).store =
        Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
          ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (s.store ⟨0, by omega⟩))
          cFlag (encodePSW s.psw) := by
    intros
    rfl
  have hPsw : s1.psw = s2.psw := by
    have h := congrArg (fun m : MachineState q w => decodePSW (m.store cFlag)) hEq
    simp only [hMkStore, Function.update_self, hCodec] at h
    exact h
  have hCell0 : s1.store ⟨0, by omega⟩ = s2.store ⟨0, by omega⟩ := by
    have h := congrArg (fun m : MachineState q w => m.store cWin) hEq
    simp only [hMkStore, hUpdNe _ _ _ _ hWNe, Function.update_self] at h
    exact h
  obtain ⟨hB1, hRB1, hOut1⟩ := h1
  obtain ⟨hB2, hRB2, hOut2⟩ := h2
  have hStoreEq : s1.store = s2.store := by
    funext c
    by_cases hc0 : c.val = 0
    · have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hcEq]
      exact hCell0
    · have e1 : s1.store c = ⟨0, hw⟩ := hOut1 c (Or.inr (by omega))
      have e2 : s2.store c = ⟨0, hw⟩ := hOut2 c (Or.inr (by omega))
      rw [e1, e2]
  have hS : s1 = s2 := by
    obtain ⟨st1, p1⟩ := s1
    obtain ⟨st2, p2⟩ := s2
    simp only [MachineState.mk.injEq]
    exact ⟨hStoreEq, hPsw⟩
  exact Subtype.ext hS

/-- Why true: trap discipline mode/relocation invariance carries non-trap to host. -/
private theorem pgb_comm_gap_notrap (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    : ∀ (i : Instr) (s : MachineState q w)
        (h : WindowSupported q w hw 1 s),
        ¬MemTrap i s →
        ¬MemTrap i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) := by
  intro i s h hnt
  have _ := hRoom
  have _ := hCells
  have hB := h.1
  have hRB := h.2.1
  have hB0 : (s.psw.rel.bound : Nat) = 0 := by omega
  have hR0 : (s.psw.rel.reloc : Nat) = 0 := by omega
  have hcW := cWin.2
  have hWNe : cWin ≠ cFlag := Ne.symm hDistinct.2.2.2.2.1
  have hUpdNe : ∀ (f : Fin q → Fin w) (u l : Fin q) (v : Fin w),
      l ≠ u → Function.update f u v l = f l := by
    intro f u l v hh
    unfold Function.update
    rw [dite_eq_right hh]
  have hMkStore :
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩).store =
        Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
          ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (s.store ⟨0, by omega⟩))
          cFlag (encodePSW s.psw) := rfl
  have hVis : VisibleMem q w hw
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) =
      VisibleMem q w hw s := by
    funext a
    by_cases ha : a = 0
    · subst ha
      have hG : AddressOk q s.psw.rel 0 := by
        unfold AddressOk
        omega
      have hH : AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel 0 := by
        show 0 ≤ (s.psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
        omega
      unfold VisibleMem
      rw [dite_eq_left hH, dite_eq_left hG]
      have eG : 0 + (s.psw.rel.reloc : Nat) = 0 := by omega
      have hG0 : (⟨0 + (s.psw.rel.reloc : Nat), hG.2⟩ : Fin q) =
          ⟨0, by omega⟩ := Fin.ext eG
      have eH : 0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel.reloc : Nat) = (cWin : Nat) := by
        show 0 + (cWin : Nat) = (cWin : Nat)
        omega
      have hH0 : (⟨0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel.reloc : Nat), hH.2⟩ : Fin q) = cWin := Fin.ext eH
      simp only [hG0, hH0, hMkStore, hUpdNe _ _ _ _ hWNe,
        Function.update_self]
    · have hGn : ¬AddressOk q s.psw.rel a := by
        unfold AddressOk
        omega
      have hHn : ¬AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel a := by
        unfold AddressOk
        show ¬(a ≤ (s.psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
        omega
      unfold VisibleMem
      rw [dite_eq_right hHn, dite_eq_right hGn]
  obtain ⟨_, hReloc, hMode⟩ := hTrap
  cases hm : s.psw.mode
  · let mid : MachineState q w := ⟨s.store, ⟨.user, s.psw.pc, s.psw.rel⟩⟩
    have hIff1 := hMode i s mid hm rfl rfl rfl rfl
    have hMidVis : VisibleMem q w hw mid = VisibleMem q w hw s := rfl
    have hIff2 := hReloc i mid
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)
        rfl rfl rfl
        (by show (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) < q; omega)
        (by show (cWin : Nat) + (s.psw.rel.bound : Nat) < q; omega)
        (hMidVis.trans hVis.symm)
    exact fun hH => hnt (hIff1.mpr (hIff2.mpr hH))
  · have hIff := hReloc i s
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)
        hm rfl rfl (by omega)
        (by show (cWin : Nat) + (s.psw.rel.bound : Nat) < q; omega)
        hVis.symm
    exact fun hH => hnt (hIff.mpr hH)

/-- Why true: innocuousness fixes mode/rel via control and pc via behavior shift. -/
private theorem pgb_comm_gap_psw (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    : ∀ (i : Instr), Innocuous q w hq hw Instr step MemTrap i →
        ∀ (s : MachineState q w) (h : WindowSupported q w hw 1 s)
          (h' : WindowSupported q w hw 1 (step i s)),
          ¬MemTrap i s →
          ¬MemTrap i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) →
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw =
            (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
              cFlag cWin ⟨s, h⟩)).psw := by
  intro i hi s h h' hnt hHnt
  have _ := hRoom
  have _ := hCells
  simp only [Innocuous, Sensitive] at hi
  have hNotCtrl : ¬ControlSensitive q w Instr step MemTrap i :=
    fun hc => hi (Or.inl hc)
  have hNotBeh : ¬BehaviorSensitive q w hq hw Instr step MemTrap i :=
    fun hb => hi (Or.inr hb)
  simp only [ControlSensitive] at hNotCtrl
  simp only [BehaviorSensitive] at hNotBeh
  have hCtrl : ∀ (u : MachineState q w), ¬MemTrap i u →
      (step i u).psw.mode = u.psw.mode ∧
        (step i u).psw.rel = u.psw.rel := by
    intro u hu
    have hM : (step i u).psw.mode = u.psw.mode := by
      by_contra hNe
      exact hNotCtrl ⟨u, hu, Or.inl hNe⟩
    have hR : (step i u).psw.rel = u.psw.rel := by
      by_contra hNe
      exact hNotCtrl ⟨u, hu, Or.inr hNe⟩
    exact ⟨hM, hR⟩
  have hBehPc : ∀ (d : Nat) (a b : MachineState q w),
      d ≠ 0 →
      a.psw.rel.bound = b.psw.rel.bound →
      (b.psw.rel.reloc : Nat) = (a.psw.rel.reloc : Nat) + d →
      VisibleMem q w hw a = VisibleMem q w hw b →
      a.psw.pc = b.psw.pc →
      (step i a).psw.mode = a.psw.mode →
      (step i a).psw.rel = a.psw.rel →
      (step i b).psw.mode = b.psw.mode →
      (step i b).psw.rel = b.psw.rel →
      ¬MemTrap i a → ¬MemTrap i b →
      (step i a).psw.pc = (step i b).psw.pc := by
    intro d a b hd hb hrel hvis hpc hma hra hmb hrb hna hnb
    by_contra hNe
    exact hNotBeh ⟨d, a, b, hd, hb, hrel, hvis, hpc, hma, hra, hmb,
      hrb, hna, hnb, Or.inr hNe⟩
  have hB := h.1
  have hRB := h.2.1
  have hB0 : (s.psw.rel.bound : Nat) = 0 := by omega
  have hR0 : (s.psw.rel.reloc : Nat) = 0 := by omega
  have hcW := cWin.2
  have hWNe : cWin ≠ cFlag := Ne.symm hDistinct.2.2.2.2.1
  have hUpdNe : ∀ (f : Fin q → Fin w) (u l : Fin q) (v : Fin w),
      l ≠ u → Function.update f u v l = f l := by
    intro f u l v hh
    unfold Function.update
    rw [dite_eq_right hh]
  have hMkStore :
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩).store =
        Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
          ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (s.store ⟨0, by omega⟩))
          cFlag (encodePSW s.psw) := rfl
  have hVis : VisibleMem q w hw
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) =
      VisibleMem q w hw s := by
    funext a
    by_cases ha : a = 0
    · subst ha
      have hG : AddressOk q s.psw.rel 0 := by
        unfold AddressOk
        omega
      have hH : AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel 0 := by
        show 0 ≤ (s.psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
        omega
      unfold VisibleMem
      rw [dite_eq_left hH, dite_eq_left hG]
      have eG : 0 + (s.psw.rel.reloc : Nat) = 0 := by omega
      have hG0 : (⟨0 + (s.psw.rel.reloc : Nat), hG.2⟩ : Fin q) =
          ⟨0, by omega⟩ := Fin.ext eG
      have eH : 0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel.reloc : Nat) = (cWin : Nat) := by
        show 0 + (cWin : Nat) = (cWin : Nat)
        omega
      have hH0 : (⟨0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel.reloc : Nat), hH.2⟩ : Fin q) = cWin := Fin.ext eH
      simp only [hG0, hH0, hMkStore, hUpdNe _ _ _ _ hWNe,
        Function.update_self]
    · have hGn : ¬AddressOk q s.psw.rel a := by
        unfold AddressOk
        omega
      have hHn : ¬AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel a := by
        unfold AddressOk
        show ¬(a ≤ (s.psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
        omega
      unfold VisibleMem
      rw [dite_eq_right hHn, dite_eq_right hGn]
  obtain ⟨hModeS, hRelS⟩ := hCtrl s hnt
  obtain ⟨hModeH, hRelH⟩ := hCtrl
    (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) hHnt
  have hPcEq : (step i s).psw.pc =
      (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)).psw.pc := by
    apply hBehPc (cWin.val) s
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)
    · exact hDistinct.2.2.1
    · rfl
    · show (cWin : Nat) = (s.psw.rel.reloc : Nat) + (cWin : Nat)
      omega
    · exact hVis.symm
    · rfl
    · exact hModeS
    · exact hRelS
    · exact hModeH
    · exact hRelH
    · exact hnt
    · exact hHnt
  have hHmode : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨s, h⟩).psw.mode = .user := rfl
  have hModeR : (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨s, h⟩)).psw.mode = .user :=
    hModeH.trans hHmode
  have hHrel : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨s, h⟩).psw.rel = ⟨cWin, s.psw.rel.bound⟩ := rfl
  have hBound : s.psw.rel.bound = (step i s).psw.rel.bound :=
    congrArg RelocBounds.bound hRelS.symm
  have hRelR : (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨s, h⟩)).psw.rel = ⟨cWin, (step i s).psw.rel.bound⟩ := by
    rw [hRelH, hHrel, hBound]
  have hRun : (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨s, h⟩)).psw =
      (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)).psw := rfl
  have hL : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).psw =
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := rfl
  have hEta : (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨s, h⟩)).psw =
      ⟨(step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)).psw.mode,
        (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)).psw.pc,
        (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)).psw.rel⟩ :=
    rfl
  rw [hModeR, hPcEq.symm, hRelR] at hEta
  rw [hRun]
  exact hL.trans hEta.symm

/-- Why true: behavior fixes visible section; locality or trap shape keeps cell 1. -/
private theorem pgb_comm_gap_vis1 (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : ∀ (i : Instr), Innocuous q w hq hw Instr step MemTrap i →
        ∀ (s : MachineState q w) (h : WindowSupported q w hw 1 s)
          (h' : WindowSupported q w hw 1 (step i s)),
          ¬MemTrap i s →
          ¬MemTrap i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) →
          VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
              ⟨step i s, h'⟩) =
            VisibleMem q w hw (RunSeq Instr step [i] (mkToHost q w hw hq
              entryPSW encodePSW cFlag cWin ⟨s, h⟩)) ∧
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
            (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
              cFlag cWin ⟨s, h⟩)).store ⟨1, by omega⟩ := by
  intro i hi s h h' hnt hHnt
  have hcW := cWin.2
  have hWNe : cWin ≠ cFlag := Ne.symm hDistinct.2.2.2.2.1
  have h1F : (⟨1, by omega⟩ : Fin q) ≠ cFlag :=
    Fin.ne_of_val_ne (Ne.symm hDistinct.2.1)
  have h1W : (⟨1, by omega⟩ : Fin q) ≠ cWin :=
    Fin.ne_of_val_ne (Ne.symm hDistinct.2.2.2.1)
  have hUpdNe : ∀ (f : Fin q → Fin w) (u l : Fin q) (v : Fin w),
      l ≠ u → Function.update f u v l = f l := by
    intro f u l v hh
    unfold Function.update
    rw [dite_eq_right hh]
  have hVisGen : ∀ (g : MachineState q w) (hg : WindowSupported q w hw 1 g),
      VisibleMem q w hw
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨g, hg⟩) =
        VisibleMem q w hw g := by
    intro g hg
    have hBg := hg.1
    have hRBg := hg.2.1
    have hB0g : (g.psw.rel.bound : Nat) = 0 := by omega
    have hR0g : (g.psw.rel.reloc : Nat) = 0 := by omega
    have hMkStoreG :
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨g, hg⟩).store =
          Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
            ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (g.store ⟨0, by omega⟩))
            cFlag (encodePSW g.psw) := rfl
    funext a
    by_cases ha : a = 0
    · subst ha
      have hG : AddressOk q g.psw.rel 0 := by
        unfold AddressOk
        omega
      have hH : AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨g, hg⟩).psw.rel 0 := by
        show 0 ≤ (g.psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
        omega
      unfold VisibleMem
      rw [dite_eq_left hH, dite_eq_left hG]
      have eG : 0 + (g.psw.rel.reloc : Nat) = 0 := by omega
      have hG0 : (⟨0 + (g.psw.rel.reloc : Nat), hG.2⟩ : Fin q) =
          ⟨0, by omega⟩ := Fin.ext eG
      have eH : 0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨g, hg⟩).psw.rel.reloc : Nat) = (cWin : Nat) := by
        show 0 + (cWin : Nat) = (cWin : Nat)
        omega
      have hH0 : (⟨0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨g, hg⟩).psw.rel.reloc : Nat), hH.2⟩ : Fin q) = cWin := Fin.ext eH
      simp only [hG0, hH0, hMkStoreG, hUpdNe _ _ _ _ hWNe,
        Function.update_self]
    · have hGn : ¬AddressOk q g.psw.rel a := by
        unfold AddressOk
        omega
      have hHn : ¬AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨g, hg⟩).psw.rel a := by
        unfold AddressOk
        show ¬(a ≤ (g.psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
        omega
      unfold VisibleMem
      rw [dite_eq_right hHn, dite_eq_right hGn]
  have hCell1 : ∀ (g : MachineState q w) (hg : WindowSupported q w hw 1 g),
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨g, hg⟩).store
        ⟨1, by omega⟩ = encodePSW entryPSW := by
    intro g hg
    have hMk : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨g, hg⟩).store =
        Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
          ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (g.store ⟨0, by omega⟩))
          cFlag (encodePSW g.psw) := rfl
    rw [hMk, hUpdNe _ _ _ _ h1F, hUpdNe _ _ _ _ h1W, Function.update_self]
  simp only [Innocuous, Sensitive] at hi
  have hNotCtrl : ¬ControlSensitive q w Instr step MemTrap i :=
    fun hc => hi (Or.inl hc)
  have hNotBeh : ¬BehaviorSensitive q w hq hw Instr step MemTrap i :=
    fun hb => hi (Or.inr hb)
  simp only [ControlSensitive] at hNotCtrl
  simp only [BehaviorSensitive] at hNotBeh
  have hCtrl : ∀ (u : MachineState q w), ¬MemTrap i u →
      (step i u).psw.mode = u.psw.mode ∧
        (step i u).psw.rel = u.psw.rel := by
    intro u hu
    have hM : (step i u).psw.mode = u.psw.mode := by
      by_contra hNe
      exact hNotCtrl ⟨u, hu, Or.inl hNe⟩
    have hR : (step i u).psw.rel = u.psw.rel := by
      by_contra hNe
      exact hNotCtrl ⟨u, hu, Or.inr hNe⟩
    exact ⟨hM, hR⟩
  have hBehVis : ∀ (d : Nat) (a b : MachineState q w),
      d ≠ 0 →
      a.psw.rel.bound = b.psw.rel.bound →
      (b.psw.rel.reloc : Nat) = (a.psw.rel.reloc : Nat) + d →
      VisibleMem q w hw a = VisibleMem q w hw b →
      a.psw.pc = b.psw.pc →
      (step i a).psw.mode = a.psw.mode →
      (step i a).psw.rel = a.psw.rel →
      (step i b).psw.mode = b.psw.mode →
      (step i b).psw.rel = b.psw.rel →
      ¬MemTrap i a → ¬MemTrap i b →
      VisibleMem q w hw (step i a) = VisibleMem q w hw (step i b) := by
    intro d a b hd hb hrel hvis hpc hma hra hmb hrb hna hnb
    by_contra hNe
    exact hNotBeh ⟨d, a, b, hd, hb, hrel, hvis, hpc, hma, hra, hmb,
      hrb, hna, hnb, Or.inl hNe⟩
  have hRB := h.2.1
  have hR0 : (s.psw.rel.reloc : Nat) = 0 := by omega
  obtain ⟨hModeS, hRelS⟩ := hCtrl s hnt
  obtain ⟨hModeH, hRelH⟩ := hCtrl
    (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) hHnt
  have hVis := hVisGen s h
  have hSuccVis : VisibleMem q w hw (step i s) =
      VisibleMem q w hw (step i (mkToHost q w hw hq entryPSW encodePSW
        cFlag cWin ⟨s, h⟩)) := by
    apply hBehVis (cWin.val) s
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)
    · exact hDistinct.2.2.1
    · rfl
    · show (cWin : Nat) = (s.psw.rel.reloc : Nat) + (cWin : Nat)
      omega
    · exact hVis.symm
    · rfl
    · exact hModeS
    · exact hRelS
    · exact hModeH
    · exact hRelH
    · exact hnt
    · exact hHnt
  have hVis' := hVisGen (step i s) h'
  have hRun : RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
      cFlag cWin ⟨s, h⟩) =
      step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) := rfl
  have hVisEq : VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW
      cFlag cWin ⟨step i s, h'⟩) =
      VisibleMem q w hw (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW
        encodePSW cFlag cWin ⟨s, h⟩)) := by
    rw [hVis', hRun]
    exact hSuccVis
  have hH1 := hCell1 s h
  have hL1 := hCell1 (step i s) h'
  have hStep1 : (step i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨s, h⟩)).store ⟨1, by omega⟩ =
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩).store
        ⟨1, by omega⟩ := by
    by_cases hTrapCase : TrapsAt q w hq Instr step encodePSW decodePSW i
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)
    · obtain ⟨_, _, hPres⟩ := hTrapCase
      exact hPres ⟨1, by omega⟩ (by simp)
    · obtain ⟨hOut, _⟩ := hLocal
      have hW0 := hDistinct.2.2.1
      have hW1 := hDistinct.2.2.2.1
      refine hOut i _ hHnt hTrapCase _ (Or.inl ?_)
      show (1 : Nat) < (cWin : Nat)
      omega
  have hCellEq : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
      (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
        cFlag cWin ⟨s, h⟩)).store ⟨1, by omega⟩ := by
    rw [hRun, hL1, hStep1, hH1]
  exact ⟨hVisEq, hCellEq⟩

/-- Why true: same-`[i]` steps agree by locality, trap agreement, innocuousness. -/
private theorem pgb_direct_gap_commute (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (classify : Instr → Bool)
    (hClassify : ∀ (i : Instr),
      Innocuous q w hq hw Instr step MemTrap i → classify i = false)
    (copyBefore copyAfter : Instr → List Instr)
    (copyDispBefore copyDispAfter allocator retSeq : List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : ∀ (i : Instr), Innocuous q w hq hw Instr step MemTrap i →
        ∀ (s : MachineState q w) (h : WindowSupported q w hw 1 s)
          (h' : WindowSupported q w hw 1 (step i s)),
          ¬MemTrap i s →
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw =
            (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
              cFlag cWin ⟨s, h⟩)).psw ∧
          VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
              ⟨step i s, h'⟩) =
            VisibleMem q w hw (RunSeq Instr step [i] (mkToHost q w hw hq
              entryPSW encodePSW cFlag cWin ⟨s, h⟩)) ∧
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
            (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
              cFlag cWin ⟨s, h⟩)).store ⟨1, by omega⟩ := by
  intro i hi s h h' hnt
  have _ := classify
  have _ := hClassify
  have _ := copyBefore
  have _ := copyAfter
  have _ := copyDispBefore
  have _ := copyDispAfter
  have _ := allocator
  have _ := retSeq
  have _ := hCodec
  have hH : ¬MemTrap i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) :=
    pgb_comm_gap_notrap q w hq hw hRoom Instr step MemTrap encodePSW decodePSW
      entryPSW cA cR cFlag cWin hCells hDistinct hTrap i s h hnt
  refine ⟨?_, ?_, ?_⟩
  · exact pgb_comm_gap_psw q w hq hw hRoom Instr step MemTrap encodePSW entryPSW
      cA cR cFlag cWin hCells hDistinct i hi s h h' hnt hH
  · exact (pgb_comm_gap_vis1 q w hq hw hRoom Instr step MemTrap encodePSW decodePSW
      entryPSW cA cR cFlag cWin hCells hDistinct hLocal i hi s h h' hnt hH).1
  · exact (pgb_comm_gap_vis1 q w hq hw hRoom Instr step MemTrap encodePSW decodePSW
      entryPSW cA cR cFlag cWin hCells hDistinct hLocal i hi s h h' hnt hH).2

/-- Gap 1 (direct path), why true: efficiency unfolds from `hClassify`;
    injectivity replays guest PSW, pc, bound, and cell0 from the flag,
    window, and host PSW via `hCodec` and `hDistinct`; innocuous commute
    runs the same instruction directly, sound by step locality, trap
    agreement, and innocuousness (effect fixed by visible section, pc,
    and cell 1). -/
private theorem gapDirect (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (classify : Instr → Bool)
    (hClassify : ∀ (i : Instr),
      Innocuous q w hq hw Instr step MemTrap i → classify i = false)
    (copyBefore copyAfter : Instr → List Instr)
    (copyDispBefore copyDispAfter allocator retSeq : List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : Efficiency q w hq hw Instr step MemTrap
        (mkControl Instr classify copyBefore copyAfter copyDispBefore
          copyDispAfter allocator retSeq) ∧
      Function.Injective
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin) ∧
      ∀ (i : Instr), Innocuous q w hq hw Instr step MemTrap i →
        ∀ (s : MachineState q w) (h : WindowSupported q w hw 1 s)
          (h' : WindowSupported q w hw 1 (step i s)),
          ¬MemTrap i s →
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw =
            (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
              cFlag cWin ⟨s, h⟩)).psw ∧
          VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
              ⟨step i s, h'⟩) =
            VisibleMem q w hw (RunSeq Instr step [i] (mkToHost q w hw hq
              entryPSW encodePSW cFlag cWin ⟨s, h⟩)) ∧
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
            (RunSeq Instr step [i] (mkToHost q w hw hq entryPSW encodePSW
              cFlag cWin ⟨s, h⟩)).store ⟨1, by omega⟩ := by
  exact ⟨pgb_direct_gap_efficiency q w hq hw hRoom Instr step MemTrap encodePSW decodePSW entryPSW
    cA cR cFlag cWin hCells hDistinct classify hClassify copyBefore copyAfter copyDispBefore
    copyDispAfter allocator retSeq hCodec hTrap hLocal, pgb_direct_gap_injective q w hq hw hRoom
    Instr step MemTrap encodePSW decodePSW entryPSW cA cR cFlag cWin hCells hDistinct classify
    hClassify copyBefore copyAfter copyDispBefore copyDispAfter allocator retSeq hCodec hTrap
    hLocal, pgb_direct_gap_commute q w hq hw hRoom Instr step MemTrap encodePSW decodePSW entryPSW
    cA cR cFlag cWin hCells hDistinct classify hClassify copyBefore copyAfter copyDispBefore
    copyDispAfter allocator retSeq hCodec hTrap hLocal⟩

/-- Why true: trap discipline mode/relocation invariance carries trap to host. -/
private theorem pgb_trap_gap_mem (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    : ∀ (i : Instr) (s : MachineState q w)
        (h : WindowSupported q w hw 1 s),
        MemTrap i s →
        MemTrap i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) := by
  intro i s h hTrapS
  have hB := h.1
  have hRB := h.2.1
  have hB0 : (s.psw.rel.bound : Nat) = 0 := by omega
  have hR0 : (s.psw.rel.reloc : Nat) = 0 := by omega
  have hcW := cWin.2
  have hWNe : cWin ≠ cFlag := Ne.symm hDistinct.2.2.2.2.1
  have hUpdNe : ∀ (f : Fin q → Fin w) (u l : Fin q) (v : Fin w),
      l ≠ u → Function.update f u v l = f l := by
    intro f u l v hh
    unfold Function.update
    rw [dite_eq_right hh]
  have hMkStore :
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩).store =
        Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
          ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (s.store ⟨0, by omega⟩))
          cFlag (encodePSW s.psw) := rfl
  have hVis : VisibleMem q w hw
      (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩) =
      VisibleMem q w hw s := by
    funext a
    by_cases ha : a = 0
    · subst ha
      have hG : AddressOk q s.psw.rel 0 := by
        unfold AddressOk
        omega
      have hH : AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel 0 := by
        show 0 ≤ (s.psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
        omega
      unfold VisibleMem
      rw [dite_eq_left hH, dite_eq_left hG]
      have eG : 0 + (s.psw.rel.reloc : Nat) = 0 := by omega
      have hG0 : (⟨0 + (s.psw.rel.reloc : Nat), hG.2⟩ : Fin q) =
          ⟨0, by omega⟩ := Fin.ext eG
      have eH : 0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel.reloc : Nat) = (cWin : Nat) := by
        show 0 + (cWin : Nat) = (cWin : Nat)
        omega
      have hH0 : (⟨0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel.reloc : Nat), hH.2⟩ : Fin q) = cWin := Fin.ext eH
      simp only [hG0, hH0, hMkStore, hUpdNe _ _ _ _ hWNe,
        Function.update_self]
    · have hGn : ¬AddressOk q s.psw.rel a := by
        unfold AddressOk
        omega
      have hHn : ¬AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨s, h⟩).psw.rel a := by
        unfold AddressOk
        show ¬(a ≤ (s.psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
        omega
      unfold VisibleMem
      rw [dite_eq_right hHn, dite_eq_right hGn]
  obtain ⟨_, hReloc, hMode⟩ := hTrap
  cases hm : s.psw.mode
  · let mid : MachineState q w := ⟨s.store, ⟨.user, s.psw.pc, s.psw.rel⟩⟩
    have hIff1 := hMode i s mid hm rfl rfl rfl rfl
    have hMidVis : VisibleMem q w hw mid = VisibleMem q w hw s := rfl
    have hIff2 := hReloc i mid
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)
        rfl rfl rfl
        (by show (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) < q; omega)
        (by show (cWin : Nat) + (s.psw.rel.bound : Nat) < q; omega)
        (hMidVis.trans hVis.symm)
    exact hIff2.mp (hIff1.mp hTrapS)
  · have hIff := hReloc i s
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)
        hm rfl rfl (by omega)
        (by show (cWin : Nat) + (s.psw.rel.bound : Nat) < q; omega)
        hVis.symm
    exact hIff.mp hTrapS

/-- Trap dispatch landing: emulated transfer lands on the trapped image. -/
private theorem pgb_trap_gap_dispatch (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (allocator : List Instr) (encodeReloc : RelocBounds q → Fin w)
    (hAllocSpec : allocator ≠ [] ∧ cA.val ≠ 0 ∧ cA.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        AllPrefixesSupervisor Instr step allocator s) ∧
      ∀ (r : RelocBounds q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.rel = r ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.mode =
          .supervisor ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).store =
          Function.update s.store cA (encodeReloc r))
    (retSeq : List Instr)
    (hRetSpec : retSeq ≠ [] ∧ cR.val ≠ 0 ∧ cR.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        ProperPrefixesSupervisor Instr step retSeq s) ∧
      ∀ (p : PSW q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).psw = p ∧
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).store =
          Function.update s.store cR (encodePSW p))
    (hEntryMode : entryPSW.mode = .supervisor)
    (hEntryRel : (entryPSW.rel.reloc : Nat) = 0)
    (hEntryBound : (entryPSW.rel.bound : Nat) = q - 1)
    (hEntryLand : (∀ p, decodePSW (encodePSW p) = p) →
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW)
    (dA dWin dR dFlag copyDispBefore copyDispAfter : List Instr)
    (hCompD : copyDispBefore = dA ++ dWin ∧ copyDispAfter = dR ++ dFlag)
    (hDA : dA ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dA s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step dA s).store c = s.store c) ∧
        (RunSeq Instr step dA s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dA s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dA s)
    (hDWin : dWin ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dWin s).store cWin =
          (fun words : List (Fin w) => (emuTrap q w hq encodePSW decodePSW
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step dWin s).store c = s.store c) ∧
        (RunSeq Instr step dWin s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dWin s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dWin s)
    (hDR : dR ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dR s).store cR =
          (fun words : List (Fin w) =>
            let g := emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step dR s).store c = s.store c) ∧
        (RunSeq Instr step dR s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dR s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dR s)
    (hDFlag : dFlag ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dFlag s).store cFlag =
          (fun words : List (Fin w) => encodePSW (emuTrap q w hq encodePSW
            decodePSW (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step dFlag s).store c = s.store c) ∧
        (RunSeq Instr step dFlag s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dFlag s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dFlag s)
    (classify : Instr → Bool)
    (copyBefore copyAfter : Instr → List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : ∀ (i : Instr) (s : MachineState q w)
        (h : WindowSupported q w hw 1 s)
        (h' : WindowSupported q w hw 1 (step i s)),
        MemTrap i s →
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).psw =
          (RunSeq Instr step (mkDispatcher Instr copyDispBefore copyDispAfter
            allocator retSeq) (step i (mkToHost q w hw hq entryPSW encodePSW
            cFlag cWin ⟨s, h⟩))).psw ∧
        VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩) =
          VisibleMem q w hw (RunSeq Instr step (mkDispatcher Instr
            copyDispBefore copyDispAfter allocator retSeq) (step i (mkToHost
            q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩))) ∧
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
          (RunSeq Instr step (mkDispatcher Instr copyDispBefore copyDispAfter
            allocator retSeq) (step i (mkToHost q w hw hq entryPSW encodePSW
            cFlag cWin ⟨s, h⟩))).store ⟨1, by omega⟩ := by
  intro i s h h' hTrapS
  have _ := hRoom
  have _ := hCells
  have _ := hEntryRel
  have _ := hEntryBound
  have _ := classify
  have _ := copyBefore
  have _ := copyAfter
  have _ := hLocal
  have hF0 := hDistinct.1
  have hF1 := hDistinct.2.1
  have hW0 := hDistinct.2.2.1
  have hW1 := hDistinct.2.2.2.1
  have hFW := hDistinct.2.2.2.2.1
  have hFA := hDistinct.2.2.2.2.2.1
  have hFR := hDistinct.2.2.2.2.2.2.1
  have hWA := hDistinct.2.2.2.2.2.2.2.1
  have hWR := hDistinct.2.2.2.2.2.2.2.2
  have hB := h.1
  have hRB := h.2.1
  have hOut := h.2.2
  have hB' := h'.1
  have hRB' := h'.2.1
  have hB0 : (s.psw.rel.bound : Nat) = 0 := by omega
  have hR0 : (s.psw.rel.reloc : Nat) = 0 := by omega
  have hB0' : ((step i s).psw.rel.bound : Nat) = 0 := by omega
  have hcW := cWin.2
  have hWNe : cWin ≠ cFlag := Ne.symm hFW
  have h1F : (⟨1, by omega⟩ : Fin q) ≠ cFlag :=
    Fin.ne_of_val_ne (Ne.symm hF1)
  have h1W : (⟨1, by omega⟩ : Fin q) ≠ cWin :=
    Fin.ne_of_val_ne (Ne.symm hW1)
  have h10 : (⟨1, by omega⟩ : Fin q) ≠ ⟨0, by omega⟩ := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  have hUpdNe : ∀ (f : Fin q → Fin w) (u l : Fin q) (v : Fin w),
      l ≠ u → Function.update f u v l = f l := by
    intro f u l v hh
    unfold Function.update
    rw [dite_eq_right hh]
  set t0 : MachineState q w :=
    mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩
  set s1 : MachineState q w := step i t0
  have hMkStore : t0.store =
      Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
        ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (s.store ⟨0, by omega⟩))
        cFlag (encodePSW s.psw) := rfl
  have hT0Flag : t0.store cFlag = encodePSW s.psw := by
    rw [hMkStore, Function.update_self]
  have hT0Win : t0.store cWin = s.store ⟨0, by omega⟩ := by
    rw [hMkStore, hUpdNe _ _ _ _ hWNe, Function.update_self]
  have hT01 : t0.store ⟨1, by omega⟩ = encodePSW entryPSW := by
    rw [hMkStore, hUpdNe _ _ _ _ h1F, hUpdNe _ _ _ _ h1W,
      Function.update_self]
  have hMemH : MemTrap i t0 :=
    pgb_trap_gap_mem q w hq hw Instr step MemTrap encodePSW decodePSW
      entryPSW cA cR cFlag cWin hDistinct hTrap i s h hTrapS
  have hTrapH : TrapsAt q w hq Instr step encodePSW decodePSW i t0 :=
    hTrap.1 i t0 hMemH
  have hLand : s1.psw = entryPSW := hEntryLand hCodec i t0 hT01 hTrapH
  obtain ⟨_, _, hTrapHPres⟩ := hTrapH
  have hTrapG : TrapsAt q w hq Instr step encodePSW decodePSW i s :=
    hTrap.1 i s hTrapS
  obtain ⟨hTrapG0, hTrapGPsw, hTrapGPres⟩ := hTrapG
  have hS1Mode : s1.psw.mode = .supervisor := by
    rw [hLand]; exact hEntryMode
  have hS1Rel : s1.psw.rel = entryPSW.rel := by rw [hLand]
  have hS1Flag : s1.store cFlag = encodePSW s.psw :=
    (hTrapHPres cFlag hF0).trans hT0Flag
  have hS1Win : s1.store cWin = s.store ⟨0, by omega⟩ :=
    (hTrapHPres cWin hW0).trans hT0Win
  have h1v : ((⟨1, by omega⟩ : Fin q).val) = 1 := rfl
  have h1le : (s.psw.rel.reloc : Nat) + (s.psw.rel.bound : Nat) + 1 ≤
      ((⟨1, by omega⟩ : Fin q).val) := by omega
  have hCell1Zero : s.store ⟨1, by omega⟩ = ⟨0, hw⟩ :=
    hOut _ (Or.inr h1le)
  have hSuccPsw : (step i s).psw = decodePSW ⟨0, hw⟩ := by
    rw [hTrapGPsw, hCell1Zero]
  have hStoreEq : Function.update (fun _ => (⟨0, hw⟩ : Fin w))
      ⟨0, by omega⟩ (s.store ⟨0, by omega⟩) = s.store := by
    funext c
    by_cases hc0 : c.val = 0
    · have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hcEq, Function.update_self]
    · rw [hUpdNe _ _ _ _ (fun he => hc0 (congrArg Fin.val he))]
      exact (hOut c (Or.inr (by omega))).symm
  have hES : Function.update s.store ⟨0, by omega⟩ (encodePSW s.psw) =
      (step i s).store := by
    funext c
    by_cases hc0 : c.val = 0
    · have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hcEq, Function.update_self]
      exact hTrapG0.symm
    · rw [hUpdNe _ _ _ _ (fun he => hc0 (congrArg Fin.val he))]
      exact (hTrapGPres c hc0).symm
  have hEmuS : emuTrap q w hq encodePSW decodePSW s = step i s := by
    show (⟨Function.update s.store ⟨0, by omega⟩ (encodePSW s.psw),
      decodePSW (s.store ⟨1, by omega⟩)⟩ : MachineState q w) = step i s
    rw [hES, hTrapGPsw.symm]
  have hRebuildOf : ∀ (fl wn : Fin w), fl = encodePSW s.psw →
      wn = s.store ⟨0, by omega⟩ →
      rebuildGuest q w hw hq decodePSW [fl, wn] = s := by
    intro fl wn hfl hwn
    subst hfl hwn
    show (⟨Function.update (fun _ => (⟨0, hw⟩ : Fin w)) ⟨0, by omega⟩
      (s.store ⟨0, by omega⟩), decodePSW (encodePSW s.psw)⟩ :
      MachineState q w) = s
    rw [hCodec s.psw, hStoreEq]
  have hEmuPswOf : ∀ (fl wn : Fin w),
      (emuTrap q w hq encodePSW decodePSW
        (rebuildGuest q w hw hq decodePSW [fl, wn])).psw =
        (step i s).psw := by
    intro fl wn
    show decodePSW ((rebuildGuest q w hw hq decodePSW [fl, wn]).store
      ⟨1, by omega⟩) = (step i s).psw
    have h1 : (rebuildGuest q w hw hq decodePSW [fl, wn]).store
        ⟨1, by omega⟩ = ⟨0, hw⟩ := by
      show Function.update (fun _ => (⟨0, hw⟩ : Fin w))
        (⟨0, by omega⟩ : Fin q) (readWindowWord w hw [fl, wn])
        (⟨1, by omega⟩ : Fin q) = (⟨0, hw⟩ : Fin w)
      rw [hUpdNe _ _ _ _ h10]
    rw [h1]
    exact hSuccPsw.symm
  set s2 : MachineState q w := RunSeq Instr step dA s1
  set s3 : MachineState q w := RunSeq Instr step dWin s2
  set s4 : MachineState q w := RunSeq Instr step allocator s3
  set s5 : MachineState q w := RunSeq Instr step dR s4
  set s6 : MachineState q w := RunSeq Instr step dFlag s5
  set s7 : MachineState q w := RunSeq Instr step retSeq s6
  obtain ⟨hDAout, hDAframe, hDArel, hDAmode, _⟩ :=
    hDA.2 s1 hS1Mode hS1Rel
  have hS2A : s2.store cA = encodeReloc entryPSW.rel := hDAout
  have hS2frame : ∀ c, c ≠ cA → s2.store c = s1.store c := hDAframe
  have hS2Rel : s2.psw.rel = entryPSW.rel := hDArel.trans hS1Rel
  have hS2Mode : s2.psw.mode = .supervisor := hDAmode
  have hS2Flag : s2.store cFlag = encodePSW s.psw :=
    (hS2frame cFlag hFA).trans hS1Flag
  have hS2Win : s2.store cWin = s.store ⟨0, by omega⟩ :=
    (hS2frame cWin hWA).trans hS1Win
  have hWords2 : [cFlag, cWin].map s2.store =
      [encodePSW s.psw, s.store ⟨0, by omega⟩] := by
    show [s2.store cFlag, s2.store cWin] = _
    rw [hS2Flag, hS2Win]
  have hRebuild2 : rebuildGuest q w hw hq decodePSW
      ([cFlag, cWin].map s2.store) = s := by
    rw [hWords2]
    exact hRebuildOf _ _ rfl rfl
  have hEmu2 : emuTrap q w hq encodePSW decodePSW
      (rebuildGuest q w hw hq decodePSW ([cFlag, cWin].map s2.store)) =
      step i s := by
    rw [hRebuild2]
    exact hEmuS
  obtain ⟨hDWinOut, hDWinFrame, hDWinRel, hDWinMode, _⟩ :=
    hDWin.2 s2 hS2Mode hS2Rel
  have hS3Win : s3.store cWin = (step i s).store ⟨0, by omega⟩ := by
    have h : s3.store cWin = (emuTrap q w hq encodePSW decodePSW
        (rebuildGuest q w hw hq decodePSW ([cFlag, cWin].map s2.store))).store
        ⟨0, by omega⟩ := hDWinOut
    rw [hEmu2] at h
    exact h
  have hS3frame : ∀ c, c ≠ cWin → s3.store c = s2.store c := hDWinFrame
  have hS3Rel : s3.psw.rel = entryPSW.rel := hDWinRel.trans hS2Rel
  have hS3Mode : s3.psw.mode = .supervisor := hDWinMode
  have hAW : cA ≠ cWin := Ne.symm hWA
  have hS3A : s3.store cA = encodeReloc entryPSW.rel :=
    (hS3frame cA hAW).trans hS2A
  have hU3 : Function.update s3.store cA (encodeReloc entryPSW.rel) =
      s3.store := by
    rw [← hS3A]
    exact Function.update_eq_self cA s3.store
  have hS3fold : ⟨Function.update s3.store cA (encodeReloc entryPSW.rel),
      s3.psw⟩ = s3 :=
    calc ⟨Function.update s3.store cA (encodeReloc entryPSW.rel), s3.psw⟩
        = ⟨s3.store, s3.psw⟩ := by rw [hU3]
      _ = s3 := rfl
  have hAlloc := hAllocSpec.2.2.2.2 entryPSW.rel s3 hS3Mode
  rw [hS3fold] at hAlloc
  obtain ⟨hS4Rel', hS4Mode', hS4Store'⟩ := hAlloc
  have hS4Rel : s4.psw.rel = entryPSW.rel := hS4Rel'
  have hS4Mode : s4.psw.mode = .supervisor := hS4Mode'
  have hS4Store : s4.store = s3.store := by
    have h := hS4Store'
    rw [hU3] at h
    exact h
  have hS4Win : s4.store cWin = (step i s).store ⟨0, by omega⟩ := by
    rw [hS4Store]
    exact hS3Win
  obtain ⟨hDRout, hDRframe, hDRrel, hDRmode, _⟩ :=
    hDR.2 s4 hS4Mode hS4Rel
  have hS5R : s5.store cR = encodePSW
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := by
    have hG : (emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq
        decodePSW ([cFlag, cWin].map s4.store))).psw = (step i s).psw :=
      hEmuPswOf (s4.store cFlag) (s4.store cWin)
    have hRed : s5.store cR = encodePSW ⟨.user,
        (emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq decodePSW
          ([cFlag, cWin].map s4.store))).psw.pc,
        ⟨cWin, (emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq
          decodePSW ([cFlag, cWin].map s4.store))).psw.rel.bound⟩⟩ := hDRout
    rw [hG] at hRed
    exact hRed
  have hS5frame : ∀ c, c ≠ cR → s5.store c = s4.store c := hDRframe
  have hS5Rel : s5.psw.rel = entryPSW.rel := hDRrel.trans hS4Rel
  have hS5Mode : s5.psw.mode = .supervisor := hDRmode
  obtain ⟨_, hDFlagFrame, hDFlagRel, hDFlagMode, _⟩ :=
    hDFlag.2 s5 hS5Mode hS5Rel
  have hS6frame : ∀ c, c ≠ cFlag → s6.store c = s5.store c := hDFlagFrame
  have hS6Rel : s6.psw.rel = entryPSW.rel := hDFlagRel.trans hS5Rel
  have hS6Mode : s6.psw.mode = .supervisor := hDFlagMode
  have hRF : cR ≠ cFlag := Ne.symm hFR
  have hS6R : s6.store cR = encodePSW
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ :=
    (hS6frame cR hRF).trans hS5R
  have hU6 : Function.update s6.store cR (encodePSW
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩) =
      s6.store := by
    rw [← hS6R]
    exact Function.update_eq_self cR s6.store
  have hS6fold : ⟨Function.update s6.store cR (encodePSW
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩),
      s6.psw⟩ = s6 :=
    calc ⟨Function.update s6.store cR (encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩),
        s6.psw⟩ = ⟨s6.store, s6.psw⟩ := by rw [hU6]
      _ = s6 := rfl
  have hRet := hRetSpec.2.2.2.2
    ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ s6 hS6Mode
  rw [hS6fold] at hRet
  obtain ⟨hS7Psw', hS7Store'⟩ := hRet
  have hS7Psw : s7.psw =
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := hS7Psw'
  have hS7Store : s7.store = s6.store := by
    have h := hS7Store'
    rw [hU6] at h
    exact h
  have hRel7 : s7.psw.rel = ⟨cWin, (step i s).psw.rel.bound⟩ := by
    rw [hS7Psw]
  have hAppend : ∀ (a b : List Instr) (t : MachineState q w),
      RunSeq Instr step (a ++ b) t =
        RunSeq Instr step b (RunSeq Instr step a t) := by
    intro a b t
    unfold RunSeq
    rw [List.foldl_append]
  have hDisp : mkDispatcher Instr copyDispBefore copyDispAfter allocator
      retSeq = dA ++ (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq)))) := by
    unfold mkDispatcher
    rw [hCompD.1, hCompD.2]
    simp only [List.append_assoc]
  have hRun : RunSeq Instr step (mkDispatcher Instr copyDispBefore
      copyDispAfter allocator retSeq) s1 = s7 := by
    rw [hDisp, hAppend, hAppend, hAppend, hAppend, hAppend]
  have hImgPsw : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).psw =
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := rfl
  have hImgStore : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).store =
      Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
        ⟨1, by omega⟩ (encodePSW entryPSW)) cWin
        ((step i s).store ⟨0, by omega⟩))
        cFlag (encodePSW (step i s).psw) := rfl
  have hImgWin : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).store cWin = (step i s).store ⟨0, by omega⟩ := by
    rw [hImgStore, hUpdNe _ _ _ _ hWNe, Function.update_self]
  have hImg1 : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).store ⟨1, by omega⟩ = encodePSW entryPSW := by
    rw [hImgStore, hUpdNe _ _ _ _ h1F, hUpdNe _ _ _ _ h1W,
      Function.update_self]
  have hWF : cWin ≠ cFlag := Ne.symm hFW
  have hS7Win : s7.store cWin = (step i s).store ⟨0, by omega⟩ := by
    rw [hS7Store]
    exact (hS6frame cWin hWF).trans ((hS5frame cWin hWR).trans hS4Win)
  have hVisEq : VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW
      cFlag cWin ⟨step i s, h'⟩) = VisibleMem q w hw s7 := by
    funext a
    by_cases ha : a = 0
    · subst ha
      have hG : AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).psw.rel 0 := by
        show 0 ≤ ((step i s).psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
        omega
      have hH : AddressOk q s7.psw.rel 0 := by
        rw [hRel7]
        show 0 ≤ ((step i s).psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
        omega
      unfold VisibleMem
      rw [dite_eq_left hH, dite_eq_left hG]
      have eG : 0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).psw.rel.reloc : Nat) = (cWin : Nat) := by
        show 0 + (cWin : Nat) = (cWin : Nat)
        omega
      have hG0 : (⟨0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).psw.rel.reloc : Nat), hG.2⟩ : Fin q) = cWin :=
        Fin.ext eG
      have eH : 0 + (s7.psw.rel.reloc : Nat) = (cWin : Nat) := by
        rw [hRel7]
        show 0 + (cWin : Nat) = (cWin : Nat)
        omega
      have hH0 : (⟨0 + (s7.psw.rel.reloc : Nat), hH.2⟩ : Fin q) = cWin :=
        Fin.ext eH
      rw [hG0, hH0, hImgWin, hS7Win]
    · have hGn : ¬AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).psw.rel a := by
        show ¬(a ≤ ((step i s).psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
        omega
      have hHn : ¬AddressOk q s7.psw.rel a := by
        rw [hRel7]
        show ¬(a ≤ ((step i s).psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
        omega
      unfold VisibleMem
      rw [dite_eq_right hHn, dite_eq_right hGn]
  have h1R : (⟨1, by omega⟩ : Fin q) ≠ cR :=
    Fin.ne_of_val_ne (Ne.symm hRetSpec.2.2.1)
  have h1A : (⟨1, by omega⟩ : Fin q) ≠ cA :=
    Fin.ne_of_val_ne (Ne.symm hAllocSpec.2.2.1)
  have hS43 : s4.store ⟨1, by omega⟩ = s3.store ⟨1, by omega⟩ := by
    rw [hS4Store]
  have hS71 : s7.store ⟨1, by omega⟩ = encodePSW entryPSW := by
    rw [hS7Store]
    exact (hS6frame _ h1F).trans ((hS5frame _ h1R).trans
      (hS43.trans ((hS3frame _ h1W).trans ((hS2frame _ h1A).trans
        ((hTrapHPres _ (by simp)).trans hT01)))))
  refine ⟨?_, ?_, ?_⟩
  · rw [hRun, hImgPsw, hS7Psw]
  · rw [hRun]
    exact hVisEq
  · rw [hRun, hImg1, hS71]

/-- Dispatcher trap entry via shared entry landing and prefix discipline. -/
private theorem pgb_trap_gap_entry (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (allocator : List Instr) (encodeReloc : RelocBounds q → Fin w)
    (hAllocSpec : allocator ≠ [] ∧ cA.val ≠ 0 ∧ cA.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        AllPrefixesSupervisor Instr step allocator s) ∧
      ∀ (r : RelocBounds q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.rel = r ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.mode =
          .supervisor ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).store =
          Function.update s.store cA (encodeReloc r))
    (retSeq : List Instr)
    (hRetSpec : retSeq ≠ [] ∧ cR.val ≠ 0 ∧ cR.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        ProperPrefixesSupervisor Instr step retSeq s) ∧
      ∀ (p : PSW q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).psw = p ∧
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).store =
          Function.update s.store cR (encodePSW p))
    (hEntryMode : entryPSW.mode = .supervisor)
    (hEntryRel : (entryPSW.rel.reloc : Nat) = 0)
    (hEntryBound : (entryPSW.rel.bound : Nat) = q - 1)
    (hEntryLand : (∀ p, decodePSW (encodePSW p) = p) →
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW)
    (dA dWin dR dFlag copyDispBefore copyDispAfter : List Instr)
    (hCompD : copyDispBefore = dA ++ dWin ∧ copyDispAfter = dR ++ dFlag)
    (hDA : dA ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dA s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step dA s).store c = s.store c) ∧
        (RunSeq Instr step dA s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dA s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dA s)
    (hDWin : dWin ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dWin s).store cWin =
          (fun words : List (Fin w) => (emuTrap q w hq encodePSW decodePSW
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step dWin s).store c = s.store c) ∧
        (RunSeq Instr step dWin s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dWin s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dWin s)
    (hDR : dR ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dR s).store cR =
          (fun words : List (Fin w) =>
            let g := emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step dR s).store c = s.store c) ∧
        (RunSeq Instr step dR s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dR s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dR s)
    (hDFlag : dFlag ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dFlag s).store cFlag =
          (fun words : List (Fin w) => encodePSW (emuTrap q w hq encodePSW
            decodePSW (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step dFlag s).store c = s.store c) ∧
        (RunSeq Instr step dFlag s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dFlag s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dFlag s)
    (classify : Instr → Bool)
    (copyBefore copyAfter : Instr → List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : DispatcherTrapEntry q w hq Instr step encodePSW decodePSW entryPSW
        (mkControl Instr classify copyBefore copyAfter copyDispBefore
          copyDispAfter allocator retSeq) := by
  have _ := hRoom
  have _ := hCells
  have _ := hEntryRel
  have _ := hEntryBound
  have _ := classify
  have _ := copyBefore
  have _ := copyAfter
  have _ := hTrap
  have _ := hLocal
  have hAppend : ∀ (a b : List Instr) (t : MachineState q w),
      RunSeq Instr step (a ++ b) t =
        RunSeq Instr step b (RunSeq Instr step a t) := by
    intro a b t
    unfold RunSeq
    rw [List.foldl_append]
  have hAllProp : ∀ (prog : List Instr) (t : MachineState q w),
      AllPrefixesSupervisor Instr step prog t →
      ProperPrefixesSupervisor Instr step prog t := by
    intro prog t hAll pre suf hEq _
    exact hAll pre suf hEq
  have hComp : ∀ (a : List Instr) (b : List Instr) (t : MachineState q w),
      ProperPrefixesSupervisor Instr step a t →
      (RunSeq Instr step a t).psw.mode = .supervisor →
      ProperPrefixesSupervisor Instr step b (RunSeq Instr step a t) →
      ProperPrefixesSupervisor Instr step (a ++ b) t := by
    intro a
    induction a with
    | nil =>
        intro b _ _ _ hB pre suf hEq hNe
        have hEq' : b = pre ++ suf := hEq
        exact hB pre suf hEq' hNe
    | cons hd tl ih =>
        intro b t hA hFull hB pre suf hEq hNe
        cases pre with
        | nil =>
            have h := hA [] (hd :: tl) rfl (by simp)
            exact h
        | cons ph pt =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            obtain ⟨rfl, hEq2⟩ := hEq
            have hA' : ProperPrefixesSupervisor Instr step tl (step hd t) := by
              intro pre' suf' hEq' hNe'
              have h := hA (hd :: pre') suf' (by rw [hEq', List.cons_append]) hNe'
              exact h
            have hFull' : (RunSeq Instr step tl (step hd t)).psw.mode =
                .supervisor := hFull
            have hB' : ProperPrefixesSupervisor Instr step b
                (RunSeq Instr step tl (step hd t)) := hB
            have h := ih b (step hd t) hA' hFull' hB' pt suf hEq2 hNe
            exact h
  unfold DispatcherTrapEntry
  intro _
  refine ⟨entryPSW.pc, rfl, ?_⟩
  intro i s h1 hTrapS
  have hLand : (step i s).psw = entryPSW := hEntryLand hCodec i s h1 hTrapS
  set s1 : MachineState q w := step i s
  set s2 : MachineState q w := RunSeq Instr step dA s1
  set s3 : MachineState q w := RunSeq Instr step dWin s2
  set s4 : MachineState q w := RunSeq Instr step allocator s3
  set s5 : MachineState q w := RunSeq Instr step dR s4
  set s6 : MachineState q w := RunSeq Instr step dFlag s5
  set s7 : MachineState q w := RunSeq Instr step retSeq s6
  have hS1Mode : s1.psw.mode = .supervisor := by
    rw [hLand]
    exact hEntryMode
  have hS1Rel : s1.psw.rel = entryPSW.rel := by rw [hLand]
  have hWA : cWin ≠ cA := hDistinct.2.2.2.2.2.2.2.1
  have hAW : cA ≠ cWin := Ne.symm hWA
  have hFR : cFlag ≠ cR := hDistinct.2.2.2.2.2.2.1
  have hRF : cR ≠ cFlag := Ne.symm hFR
  obtain ⟨hDAout, _, hDArel, hDAmode, hDAprop⟩ :=
    hDA.2 s1 hS1Mode hS1Rel
  have hS2Mode : s2.psw.mode = .supervisor := hDAmode
  have hS2Rel : s2.psw.rel = entryPSW.rel := hDArel.trans hS1Rel
  have hS2A : s2.store cA = encodeReloc entryPSW.rel := hDAout
  obtain ⟨_, hDWinFrame, _, hDWinMode, hDWinProp⟩ :=
    hDWin.2 s2 hS2Mode hS2Rel
  have hS3Mode : s3.psw.mode = .supervisor := hDWinMode
  have hS3A : s3.store cA = encodeReloc entryPSW.rel :=
    (hDWinFrame cA hAW).trans hS2A
  have hU3 : Function.update s3.store cA (encodeReloc entryPSW.rel) =
      s3.store := by
    rw [← hS3A]
    exact Function.update_eq_self cA s3.store
  have hS3fold : ⟨Function.update s3.store cA (encodeReloc entryPSW.rel),
      s3.psw⟩ = s3 := by
    calc ⟨Function.update s3.store cA (encodeReloc entryPSW.rel), s3.psw⟩
        = ⟨s3.store, s3.psw⟩ := by rw [hU3]
      _ = s3 := rfl
  have hAlloc := hAllocSpec.2.2.2.2 entryPSW.rel s3 hS3Mode
  rw [hS3fold] at hAlloc
  obtain ⟨hS4Rel, hS4Mode, _⟩ := hAlloc
  obtain ⟨hDRout, _, hDRrel, hDRmode, hDRprop⟩ :=
    hDR.2 s4 hS4Mode hS4Rel
  have hS5Mode : s5.psw.mode = .supervisor := hDRmode
  have hS5Rel : s5.psw.rel = entryPSW.rel := hDRrel.trans hS4Rel
  have hS5R : s5.store cR = encodePSW ⟨.user,
      (emuTrap q w hq encodePSW decodePSW
        (rebuildGuest q w hw hq decodePSW ([cFlag, cWin].map s4.store))).psw.pc,
      ⟨cWin, (emuTrap q w hq encodePSW decodePSW
        (rebuildGuest q w hw hq decodePSW ([cFlag, cWin].map s4.store))).psw.rel.bound⟩⟩ :=
    hDRout
  set pRet : PSW q := ⟨.user,
    (emuTrap q w hq encodePSW decodePSW
      (rebuildGuest q w hw hq decodePSW ([cFlag, cWin].map s4.store))).psw.pc,
    ⟨cWin, (emuTrap q w hq encodePSW decodePSW
      (rebuildGuest q w hw hq decodePSW ([cFlag, cWin].map s4.store))).psw.rel.bound⟩⟩
    with hPRet
  obtain ⟨_, hDFlagFrame, _, hDFlagMode, hDFlagProp⟩ :=
    hDFlag.2 s5 hS5Mode hS5Rel
  have hS6Mode : s6.psw.mode = .supervisor := hDFlagMode
  have hS6R : s6.store cR = encodePSW pRet :=
    (hDFlagFrame cR hRF).trans hS5R
  have hU6 : Function.update s6.store cR (encodePSW pRet) = s6.store := by
    rw [← hS6R]
    exact Function.update_eq_self cR s6.store
  have hS6fold : ⟨Function.update s6.store cR (encodePSW pRet), s6.psw⟩ =
      s6 := by
    calc ⟨Function.update s6.store cR (encodePSW pRet), s6.psw⟩
        = ⟨s6.store, s6.psw⟩ := by rw [hU6]
      _ = s6 := rfl
  have hRet := hRetSpec.2.2.2.2 pRet s6 hS6Mode
  rw [hS6fold] at hRet
  obtain ⟨hS7Psw, _⟩ := hRet
  have hDisp : mkDispatcher Instr copyDispBefore copyDispAfter allocator
      retSeq = dA ++ (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq)))) := by
    unfold mkDispatcher
    rw [hCompD.1, hCompD.2]
    simp only [List.append_assoc]
  have hRun : RunSeq Instr step (mkDispatcher Instr copyDispBefore
      copyDispAfter allocator retSeq) s1 = s7 := by
    rw [hDisp, hAppend, hAppend, hAppend, hAppend, hAppend]
  have hAllocProp : ProperPrefixesSupervisor Instr step allocator s3 :=
    hAllProp allocator s3 (hAllocSpec.2.2.2.1 s3 hS3Mode)
  have hRetProp : ProperPrefixesSupervisor Instr step retSeq s6 :=
    hRetSpec.2.2.2.1 s6 hS6Mode
  have hProp5 : ProperPrefixesSupervisor Instr step (dFlag ++ retSeq) s5 :=
    hComp dFlag retSeq s5 hDFlagProp hS6Mode hRetProp
  have hProp4 : ProperPrefixesSupervisor Instr step (dR ++ (dFlag ++ retSeq)) s4 :=
    hComp dR (dFlag ++ retSeq) s4 hDRprop hS5Mode hProp5
  have hProp3 : ProperPrefixesSupervisor Instr step
      (allocator ++ (dR ++ (dFlag ++ retSeq))) s3 :=
    hComp allocator (dR ++ (dFlag ++ retSeq)) s3 hAllocProp hS4Mode hProp4
  have hProp2 : ProperPrefixesSupervisor Instr step
      (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq)))) s2 :=
    hComp dWin (allocator ++ (dR ++ (dFlag ++ retSeq))) s2 hDWinProp hS3Mode hProp3
  have hProp1 : ProperPrefixesSupervisor Instr step
      (dA ++ (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq))))) s1 :=
    hComp dA (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq)))) s1 hDAprop hS2Mode
      hProp2
  refine ⟨hLand, ?_, ?_, ?_⟩
  · rw [hLand]
  · show ProperPrefixesSupervisor Instr step (mkDispatcher Instr copyDispBefore
      copyDispAfter allocator retSeq) s1
    rw [hDisp]
    exact hProp1
  · show (RunSeq Instr step (mkDispatcher Instr copyDispBefore copyDispAfter
      allocator retSeq) s1).psw.mode = .user
    rw [hRun, hS7Psw, hPRet]

/-- Gap 2 (trap path), why true: guest traps are uniform trap transfers, so
    table copies that emulate the transfer on the flag/window reconstruction
    land the dispatcher on the trapped-guest image; allocator and return
    install target rel and PSW; entry landing plus copy, allocator, and
    return prefix discipline give dispatcher trap entry. -/
private theorem gapTrap (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (allocator : List Instr) (encodeReloc : RelocBounds q → Fin w)
    (hAllocSpec : allocator ≠ [] ∧ cA.val ≠ 0 ∧ cA.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        AllPrefixesSupervisor Instr step allocator s) ∧
      ∀ (r : RelocBounds q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.rel = r ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.mode =
          .supervisor ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).store =
          Function.update s.store cA (encodeReloc r))
    (retSeq : List Instr)
    (hRetSpec : retSeq ≠ [] ∧ cR.val ≠ 0 ∧ cR.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        ProperPrefixesSupervisor Instr step retSeq s) ∧
      ∀ (p : PSW q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).psw = p ∧
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).store =
          Function.update s.store cR (encodePSW p))
    (hEntryMode : entryPSW.mode = .supervisor)
    (hEntryRel : (entryPSW.rel.reloc : Nat) = 0)
    (hEntryBound : (entryPSW.rel.bound : Nat) = q - 1)
    (hEntryLand : (∀ p, decodePSW (encodePSW p) = p) →
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW)
    (dA dWin dR dFlag copyDispBefore copyDispAfter : List Instr)
    (hCompD : copyDispBefore = dA ++ dWin ∧ copyDispAfter = dR ++ dFlag)
    (hDA : dA ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dA s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step dA s).store c = s.store c) ∧
        (RunSeq Instr step dA s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dA s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dA s)
    (hDWin : dWin ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dWin s).store cWin =
          (fun words : List (Fin w) => (emuTrap q w hq encodePSW decodePSW
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step dWin s).store c = s.store c) ∧
        (RunSeq Instr step dWin s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dWin s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dWin s)
    (hDR : dR ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dR s).store cR =
          (fun words : List (Fin w) =>
            let g := emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step dR s).store c = s.store c) ∧
        (RunSeq Instr step dR s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dR s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dR s)
    (hDFlag : dFlag ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dFlag s).store cFlag =
          (fun words : List (Fin w) => encodePSW (emuTrap q w hq encodePSW
            decodePSW (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step dFlag s).store c = s.store c) ∧
        (RunSeq Instr step dFlag s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dFlag s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dFlag s)
    (classify : Instr → Bool)
    (copyBefore copyAfter : Instr → List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    : (∀ (i : Instr) (s : MachineState q w)
        (h : WindowSupported q w hw 1 s),
        MemTrap i s →
        MemTrap i (mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)) ∧
      (∀ (i : Instr) (s : MachineState q w)
        (h : WindowSupported q w hw 1 s)
        (h' : WindowSupported q w hw 1 (step i s)),
        MemTrap i s →
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).psw =
          (RunSeq Instr step (mkDispatcher Instr copyDispBefore copyDispAfter
            allocator retSeq) (step i (mkToHost q w hw hq entryPSW encodePSW
            cFlag cWin ⟨s, h⟩))).psw ∧
        VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩) =
          VisibleMem q w hw (RunSeq Instr step (mkDispatcher Instr
            copyDispBefore copyDispAfter allocator retSeq) (step i (mkToHost
            q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩))) ∧
        (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
          ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
          (RunSeq Instr step (mkDispatcher Instr copyDispBefore copyDispAfter
            allocator retSeq) (step i (mkToHost q w hw hq entryPSW encodePSW
            cFlag cWin ⟨s, h⟩))).store ⟨1, by omega⟩) ∧
      DispatcherTrapEntry q w hq Instr step encodePSW decodePSW entryPSW
        (mkControl Instr classify copyBefore copyAfter copyDispBefore
          copyDispAfter allocator retSeq) := by
  refine ⟨?_, ?_, ?_⟩
  · exact pgb_trap_gap_mem q w hq hw Instr step MemTrap encodePSW decodePSW
      entryPSW cA cR cFlag cWin hDistinct hTrap
  · exact pgb_trap_gap_dispatch q w hq hw hRoom Instr step MemTrap encodePSW
      decodePSW entryPSW cA cR cFlag cWin hCells hDistinct allocator
      encodeReloc hAllocSpec retSeq hRetSpec hEntryMode hEntryRel hEntryBound
      hEntryLand dA dWin dR dFlag copyDispBefore copyDispAfter hCompD hDA
      hDWin hDR hDFlag classify copyBefore copyAfter hCodec hTrap hLocal
  · exact pgb_trap_gap_entry q w hq hw hRoom Instr step MemTrap encodePSW
      decodePSW entryPSW cA cR cFlag cWin hCells hDistinct allocator
      encodeReloc hAllocSpec retSeq hRetSpec hEntryMode hEntryRel hEntryBound
      hEntryLand dA dWin dR dFlag copyDispBefore copyDispAfter hCompD hDA
      hDWin hDR hDFlag classify copyBefore copyAfter hCodec hTrap hLocal

/-- Scratch cell choice: `cA` when it differs from `cR`, else the first of
    `5`, `4`, `3`, `2` differing from `cFlag`, `cWin`, and `cA`. -/
private def pickScratch (q : Nat) (hRoom : 6 ≤ q) (cA cR cFlag cWin : Fin q) :
    Fin q :=
  if cA = cR then
    let c5 : Fin q := ⟨5, by omega⟩
    let c4 : Fin q := ⟨4, by omega⟩
    let c3 : Fin q := ⟨3, by omega⟩
    let c2 : Fin q := ⟨2, by omega⟩
    if c5 ≠ cFlag ∧ c5 ≠ cWin ∧ c5 ≠ cA then c5
    else if c4 ≠ cFlag ∧ c4 ≠ cWin ∧ c4 ≠ cA then c4
    else if c3 ≠ cFlag ∧ c3 ≠ cWin ∧ c3 ≠ cA then c3
    else c2
  else cA

/-- The scratch cell is a non-trap cell distinct from the flag, window, and
    return input cells. -/
private theorem pickScratch_distinct (q : Nat) (hRoom : 6 ≤ q)
    (cA cR cFlag cWin : Fin q)
    (hcA0 : cA.val ≠ 0) (hcA1 : cA.val ≠ 1)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    : (pickScratch q hRoom cA cR cFlag cWin).val ≠ 0 ∧
      (pickScratch q hRoom cA cR cFlag cWin).val ≠ 1 ∧
      pickScratch q hRoom cA cR cFlag cWin ≠ cFlag ∧
      pickScratch q hRoom cA cR cFlag cWin ≠ cWin ∧
      pickScratch q hRoom cA cR cFlag cWin ≠ cR := by
  obtain ⟨_, _, _, _, _, hFlagA, _, hWinA, _⟩ := hDistinct
  by_cases hEq : cA = cR
  · simp only [pickScratch, ite_eq_left hEq]
    split_ifs with h1 h2 h3
    · have h5R : (⟨5, by omega⟩ : Fin q) ≠ cR := by
        have h5A := h1.2.2
        rwa [hEq] at h5A
      exact ⟨by simp, by simp, h1.1, h1.2.1, h5R⟩
    · have h4R : (⟨4, by omega⟩ : Fin q) ≠ cR := by
        have h4A := h2.2.2
        rwa [hEq] at h4A
      exact ⟨by simp, by simp, h2.1, h2.2.1, h4R⟩
    · have h3R : (⟨3, by omega⟩ : Fin q) ≠ cR := by
        have h3A := h3.2.2
        rwa [hEq] at h3A
      exact ⟨by simp, by simp, h3.1, h3.2.1, h3R⟩
    · subst hEq
      have d5 : (⟨5, by omega⟩ : Fin q) = cFlag ∨
            (⟨5, by omega⟩ : Fin q) = cWin ∨
            (⟨5, by omega⟩ : Fin q) = cA := by
        by_contra h
        simp only [not_or] at h
        exact h1 h
      have d4 : (⟨4, by omega⟩ : Fin q) = cFlag ∨
            (⟨4, by omega⟩ : Fin q) = cWin ∨
            (⟨4, by omega⟩ : Fin q) = cA := by
        by_contra h
        simp only [not_or] at h
        exact h2 h
      have d3 : (⟨3, by omega⟩ : Fin q) = cFlag ∨
            (⟨3, by omega⟩ : Fin q) = cWin ∨
            (⟨3, by omega⟩ : Fin q) = cA := by
        by_contra h
        simp only [not_or] at h
        exact h3 h
      rcases d5 with d5 | d5 | d5 <;> rcases d4 with d4 | d4 | d4 <;>
        rcases d3 with d3 | d3 | d3 <;> subst_vars <;> simp_all
  · simp only [pickScratch, ite_eq_right hEq]
    exact ⟨hcA0, hcA1, Ne.symm hFlagA, Ne.symm hWinA, hEq⟩

/-- Sensitive-path commute subgap: interpretive routines emulate the guest
    step on the flag/scratch reconstruction in both copy orders. -/
private theorem pgb_sens4_gap_commute (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (allocator : List Instr) (encodeReloc : RelocBounds q → Fin w)
    (hAllocSpec : allocator ≠ [] ∧ cA.val ≠ 0 ∧ cA.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        AllPrefixesSupervisor Instr step allocator s) ∧
      ∀ (r : RelocBounds q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.rel = r ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.mode =
          .supervisor ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).store =
          Function.update s.store cA (encodeReloc r))
    (retSeq : List Instr)
    (hRetSpec : retSeq ≠ [] ∧ cR.val ≠ 0 ∧ cR.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        ProperPrefixesSupervisor Instr step retSeq s) ∧
      ∀ (p : PSW q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).psw = p ∧
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).store =
          Function.update s.store cR (encodePSW p))
    (hEntryMode : entryPSW.mode = .supervisor)
    (hEntryRel : (entryPSW.rel.reloc : Nat) = 0)
    (hEntryBound : (entryPSW.rel.bound : Nat) = q - 1)
    (hEntryLand : (∀ p, decodePSW (encodePSW p) = p) →
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW)
    (cS : Fin q)
    (hScratchEq : cS = pickScratch q hRoom cA cR cFlag cWin)
    (hScratchDistinct : cS.val ≠ 0 ∧ cS.val ≠ 1 ∧ cS ≠ cFlag ∧
      cS ≠ cWin ∧ cS ≠ cR)
    (sWin wWin wR wFlag wA copyBefore copyAfter : Instr → List Instr)
    (hCompR : (cA = cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wA i ∧
        copyAfter i = wR i ++ wFlag i) ∧
      (cA ≠ cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i ∧
        copyAfter i = []))
    (hSWin : ∀ (i : Instr), (sWin i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (sWin i) s).store cS =
          (fun words : List (Fin w) => readWindowWord w hw words)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cS →
          (RunSeq Instr step (sWin i) s).store c = s.store c) ∧
        (RunSeq Instr step (sWin i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (sWin i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (sWin i) s)
    (hWWin : ∀ (i : Instr), (wWin i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wWin i) s).store cWin =
          (fun words : List (Fin w) => (step i
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step (wWin i) s).store c = s.store c) ∧
        (RunSeq Instr step (wWin i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wWin i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wWin i) s)
    (hWR : ∀ (i : Instr), (wR i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wR i) s).store cR =
          (fun words : List (Fin w) =>
            let g := step i (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step (wR i) s).store c = s.store c) ∧
        (RunSeq Instr step (wR i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wR i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wR i) s)
    (hWFlag : ∀ (i : Instr), (wFlag i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wFlag i) s).store cFlag =
          (fun words : List (Fin w) => encodePSW (step i
            (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step (wFlag i) s).store c = s.store c) ∧
        (RunSeq Instr step (wFlag i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wFlag i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wFlag i) s)
    (hWA : ∀ (i : Instr), (wA i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wA i) s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step (wA i) s).store c = s.store c) ∧
        (RunSeq Instr step (wA i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wA i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wA i) s)
    (classify : Instr → Bool)
    (hClassifySens : ∀ (i : Instr),
      ¬Innocuous q w hq hw Instr step MemTrap i → classify i = true)
    (copyDispBefore copyDispAfter : List Instr)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hSensSubsetPriv : ∀ (i : Instr),
      Sensitive q w hq hw Instr step MemTrap i →
        Privileged q w hq Instr step MemTrap encodePSW decodePSW i)
    : (∀ (i : Instr), ¬Innocuous q w hq hw Instr step MemTrap i →
        ∀ (s : MachineState q w) (h : WindowSupported q w hw 1 s)
          (h' : WindowSupported q w hw 1 (step i s)),
          ¬MemTrap i s →
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw =
            (RunSeq Instr step (mkRoutine Instr i copyBefore copyAfter
              allocator retSeq (classify i)) (mkToHost q w hw hq entryPSW
              encodePSW cFlag cWin ⟨s, h⟩)).psw ∧
          VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
              ⟨step i s, h'⟩) =
            VisibleMem q w hw (RunSeq Instr step (mkRoutine Instr i
              copyBefore copyAfter allocator retSeq (classify i)) (mkToHost
              q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)) ∧
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
            (RunSeq Instr step (mkRoutine Instr i copyBefore copyAfter
              allocator retSeq (classify i)) (mkToHost q w hw hq entryPSW
              encodePSW cFlag cWin ⟨s, h⟩)).store ⟨1, by omega⟩) := by
  intro i hNotInn s h h' hnt
  have _ := hLocal
  have _ := copyDispBefore
  have _ := copyDispAfter
  have _ := hEntryRel
  have _ := hEntryBound
  have hClass := hClassifySens i hNotInn
  have hSens : Sensitive q w hq hw Instr step MemTrap i :=
    Classical.byContradiction (fun hNS => hNotInn hNS)
  have hPriv := hSensSubsetPriv i hSens
  have hF0 := hDistinct.1
  have hF1 := hDistinct.2.1
  have hW0 := hDistinct.2.2.1
  have hW1 := hDistinct.2.2.2.1
  have hFW := hDistinct.2.2.2.2.1
  have hFA := hDistinct.2.2.2.2.2.1
  have hFR := hDistinct.2.2.2.2.2.2.1
  have hWinA := hDistinct.2.2.2.2.2.2.2.1
  have hWinR := hDistinct.2.2.2.2.2.2.2.2
  have hS1 := hScratchDistinct.2.1
  have hSF := hScratchDistinct.2.2.1
  have hSW := hScratchDistinct.2.2.2.1
  have hSR := hScratchDistinct.2.2.2.2
  have hcA1 := hAllocSpec.2.2.1
  have hcR1 := hRetSpec.2.2.1
  have hB := h.1
  have hRB := h.2.1
  have hOut := h.2.2
  have hB' := h'.1
  have hRB' := h'.2.1
  have hB0 : (s.psw.rel.bound : Nat) = 0 := by omega
  have hR0 : (s.psw.rel.reloc : Nat) = 0 := by omega
  have hB0' : ((step i s).psw.rel.bound : Nat) = 0 := by omega
  have hcW := cWin.2
  have hWNe : cWin ≠ cFlag := Ne.symm hFW
  have h1F : (⟨1, by omega⟩ : Fin q) ≠ cFlag :=
    Fin.ne_of_val_ne (Ne.symm hF1)
  have h1W : (⟨1, by omega⟩ : Fin q) ≠ cWin :=
    Fin.ne_of_val_ne (Ne.symm hW1)
  have h1S : (⟨1, by omega⟩ : Fin q) ≠ cS :=
    Fin.ne_of_val_ne (Ne.symm hS1)
  have h1A : (⟨1, by omega⟩ : Fin q) ≠ cA :=
    Fin.ne_of_val_ne (Ne.symm hcA1)
  have h1R : (⟨1, by omega⟩ : Fin q) ≠ cR :=
    Fin.ne_of_val_ne (Ne.symm hcR1)
  have hUpdNe : ∀ (f : Fin q → Fin w) (u l : Fin q) (v : Fin w),
      l ≠ u → Function.update f u v l = f l := by
    intro f u l v hh
    unfold Function.update
    rw [dite_eq_right hh]
  set t0 : MachineState q w :=
    mkToHost q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩
  set s1 : MachineState q w := step i t0
  have hMkStore : t0.store =
      Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
        ⟨1, by omega⟩ (encodePSW entryPSW)) cWin (s.store ⟨0, by omega⟩))
        cFlag (encodePSW s.psw) := rfl
  have hT0Flag : t0.store cFlag = encodePSW s.psw := by
    rw [hMkStore, Function.update_self]
  have hT0Win : t0.store cWin = s.store ⟨0, by omega⟩ := by
    rw [hMkStore, hUpdNe _ _ _ _ hWNe, Function.update_self]
  have hT01 : t0.store ⟨1, by omega⟩ = encodePSW entryPSW := by
    rw [hMkStore, hUpdNe _ _ _ _ h1F, hUpdNe _ _ _ _ h1W,
      Function.update_self]
  have hMemH : ¬MemTrap i t0 :=
    pgb_comm_gap_notrap q w hq hw hRoom Instr step MemTrap encodePSW
      decodePSW entryPSW cA cR cFlag cWin hCells hDistinct hTrap i s h hnt
  let sSup : MachineState q w :=
    ⟨t0.store, ⟨.supervisor, t0.psw.pc, t0.psw.rel⟩⟩
  have hIff : MemTrap i sSup ↔ MemTrap i t0 :=
    hTrap.2.2 i sSup t0 rfl rfl rfl rfl rfl
  have hMemSup : ¬MemTrap i sSup := fun hh => hMemH (hIff.mp hh)
  obtain ⟨hTrapH, _⟩ := hPriv sSup t0 rfl rfl rfl rfl rfl hMemSup hMemH
  have hLand : s1.psw = entryPSW :=
    hEntryLand hCodec i t0 hT01 hTrapH
  obtain ⟨_, _, hTrapHPres⟩ := hTrapH
  have hS1Mode : s1.psw.mode = .supervisor := by
    rw [hLand]
    exact hEntryMode
  have hS1Rel : s1.psw.rel = entryPSW.rel := by rw [hLand]
  have hS1Flag : s1.store cFlag = encodePSW s.psw :=
    (hTrapHPres cFlag hF0).trans hT0Flag
  have hS1Win : s1.store cWin = s.store ⟨0, by omega⟩ :=
    (hTrapHPres cWin hW0).trans hT0Win
  have hStoreEq : Function.update (fun _ => (⟨0, hw⟩ : Fin w))
      ⟨0, by omega⟩ (s.store ⟨0, by omega⟩) = s.store := by
    funext c
    by_cases hc0 : c.val = 0
    · have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hcEq, Function.update_self]
    · rw [hUpdNe _ _ _ _ (fun he => hc0 (congrArg Fin.val he))]
      exact (hOut c (Or.inr (by omega))).symm
  have hRebuildOf : ∀ (fl wn : Fin w), fl = encodePSW s.psw →
      wn = s.store ⟨0, by omega⟩ →
      rebuildGuest q w hw hq decodePSW [fl, wn] = s := by
    intro fl wn hfl hwn
    subst hfl hwn
    show (⟨Function.update (fun _ => (⟨0, hw⟩ : Fin w)) ⟨0, by omega⟩
      (s.store ⟨0, by omega⟩), decodePSW (encodePSW s.psw)⟩ :
      MachineState q w) = s
    rw [hCodec s.psw, hStoreEq]
  set s2 : MachineState q w := RunSeq Instr step (sWin i) s1
  obtain ⟨hSWinOut, hSWinFrame, hSWinRel, hSWinMode, _⟩ :=
    (hSWin i).2 s1 hS1Mode hS1Rel
  have hWords1 : [cFlag, cWin].map s1.store =
      [encodePSW s.psw, s.store ⟨0, by omega⟩] := by
    show [s1.store cFlag, s1.store cWin] = _
    rw [hS1Flag, hS1Win]
  have hS2S : s2.store cS = s.store ⟨0, by omega⟩ := by
    have hbb : s2.store cS =
        readWindowWord w hw ([cFlag, cWin].map s1.store) := hSWinOut
    rw [hWords1] at hbb
    exact hbb
  have hS2frame : ∀ c, c ≠ cS → s2.store c = s1.store c := hSWinFrame
  have hS2Rel : s2.psw.rel = entryPSW.rel := hSWinRel.trans hS1Rel
  have hS2Mode : s2.psw.mode = .supervisor := hSWinMode
  have hFS : cFlag ≠ cS := Ne.symm hSF
  have hWS : cWin ≠ cS := Ne.symm hSW
  have hS2Flag : s2.store cFlag = encodePSW s.psw :=
    (hS2frame cFlag hFS).trans hS1Flag
  have hS2Win : s2.store cWin = s.store ⟨0, by omega⟩ :=
    (hS2frame cWin hWS).trans hS1Win
  set s3 : MachineState q w := RunSeq Instr step (wWin i) s2
  obtain ⟨hWWinOut, hWWinFrame, hWWinRel, hWWinMode, _⟩ :=
    (hWWin i).2 s2 hS2Mode hS2Rel
  have hWords2 : [cFlag, cS].map s2.store =
      [encodePSW s.psw, s.store ⟨0, by omega⟩] := by
    show [s2.store cFlag, s2.store cS] = _
    rw [hS2Flag, hS2S]
  have hR2 : rebuildGuest q w hw hq decodePSW
      ([cFlag, cS].map s2.store) = s := by
    rw [hWords2]
    exact hRebuildOf _ _ rfl rfl
  have hSt2 : step i (rebuildGuest q w hw hq decodePSW
      ([cFlag, cS].map s2.store)) = step i s := by rw [hR2]
  have hS3Win : s3.store cWin = (step i s).store ⟨0, by omega⟩ := by
    have hbb : s3.store cWin = (step i (rebuildGuest q w hw hq decodePSW
      ([cFlag, cS].map s2.store))).store ⟨0, by omega⟩ := hWWinOut
    rw [hSt2] at hbb
    exact hbb
  have hS3frame : ∀ c, c ≠ cWin → s3.store c = s2.store c := hWWinFrame
  have hS3Rel : s3.psw.rel = entryPSW.rel := hWWinRel.trans hS2Rel
  have hS3Mode : s3.psw.mode = .supervisor := hWWinMode
  have hS3Flag : s3.store cFlag = encodePSW s.psw :=
    (hS3frame cFlag hFW).trans hS2Flag
  have hS3S : s3.store cS = s.store ⟨0, by omega⟩ :=
    (hS3frame cS hSW).trans hS2S
  have hImgPsw : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).psw =
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := rfl
  have hImgStore : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).store =
      Function.update (Function.update (Function.update (fun _ => ⟨0, hw⟩)
        ⟨1, by omega⟩ (encodePSW entryPSW)) cWin
        ((step i s).store ⟨0, by omega⟩))
        cFlag (encodePSW (step i s).psw) := rfl
  have hImgWin : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).store cWin = (step i s).store ⟨0, by omega⟩ := by
    rw [hImgStore, hUpdNe _ _ _ _ hWNe, Function.update_self]
  have hImg1 : (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
      ⟨step i s, h'⟩).store ⟨1, by omega⟩ = encodePSW entryPSW := by
    rw [hImgStore, hUpdNe _ _ _ _ h1F, hUpdNe _ _ _ _ h1W,
      Function.update_self]
  have hAppend : ∀ (a b : List Instr) (t : MachineState q w),
      RunSeq Instr step (a ++ b) t =
        RunSeq Instr step b (RunSeq Instr step a t) := by
    intro a b t
    unfold RunSeq
    rw [List.foldl_append]
  have hBase : mkRoutine Instr i copyBefore copyAfter allocator retSeq
      (classify i) =
      [i] ++ copyBefore i ++ allocator ++ copyAfter i ++ retSeq := by
    simp only [mkRoutine, hClass]
  have hRun1 : RunSeq Instr step [i] t0 = s1 := rfl
  have hRunNil : ∀ (t : MachineState q w), RunSeq Instr step [] t = t :=
    fun t => rfl
  by_cases hEq : cA = cR
  · have hCase := hCompR.1 hEq i
    obtain ⟨hCB, hCA⟩ := hCase
    have hSA : cS ≠ cA := fun hh => hSR (hh.trans hEq)
    set s4 : MachineState q w := RunSeq Instr step (wA i) s3
    obtain ⟨hWAOut, hWAFrame, _, hWAMode, _⟩ :=
      (hWA i).2 s3 hS3Mode hS3Rel
    have hS4A : s4.store cA = encodeReloc entryPSW.rel := hWAOut
    have hS4frame : ∀ c, c ≠ cA → s4.store c = s3.store c := hWAFrame
    have hS4Mode : s4.psw.mode = .supervisor := hWAMode
    have hS4Flag : s4.store cFlag = encodePSW s.psw :=
      (hS4frame cFlag hFA).trans hS3Flag
    have hS4S : s4.store cS = s.store ⟨0, by omega⟩ :=
      (hS4frame cS hSA).trans hS3S
    have hS4Win : s4.store cWin = (step i s).store ⟨0, by omega⟩ :=
      (hS4frame cWin hWinA).trans hS3Win
    set s5 : MachineState q w := RunSeq Instr step allocator s4
    have hU4 : Function.update s4.store cA (encodeReloc entryPSW.rel) =
        s4.store := by
      rw [← hS4A]
      exact Function.update_eq_self cA s4.store
    have hS4fold : ⟨Function.update s4.store cA (encodeReloc entryPSW.rel),
        s4.psw⟩ = s4 := by
      calc ⟨Function.update s4.store cA (encodeReloc entryPSW.rel),
            s4.psw⟩ = ⟨s4.store, s4.psw⟩ := by rw [hU4]
        _ = s4 := rfl
    have hAlloc := hAllocSpec.2.2.2.2 entryPSW.rel s4 hS4Mode
    rw [hS4fold] at hAlloc
    obtain ⟨hS5Rel', hS5Mode', hS5Store'⟩ := hAlloc
    have hS5Rel : s5.psw.rel = entryPSW.rel := hS5Rel'
    have hS5Mode : s5.psw.mode = .supervisor := hS5Mode'
    have hS5Store : s5.store = s4.store := by
      have hhh := hS5Store'
      rw [hU4] at hhh
      exact hhh
    have hS5Flag : s5.store cFlag = encodePSW s.psw := by
      rw [hS5Store]
      exact hS4Flag
    have hS5S : s5.store cS = s.store ⟨0, by omega⟩ := by
      rw [hS5Store]
      exact hS4S
    have hS5Win : s5.store cWin = (step i s).store ⟨0, by omega⟩ := by
      rw [hS5Store]
      exact hS4Win
    set s6 : MachineState q w := RunSeq Instr step (wR i) s5
    obtain ⟨hWROut, hWRFrame, hWRRel, hWRMode, _⟩ :=
      (hWR i).2 s5 hS5Mode hS5Rel
    have hWords5 : [cFlag, cS].map s5.store =
        [encodePSW s.psw, s.store ⟨0, by omega⟩] := by
      show [s5.store cFlag, s5.store cS] = _
      rw [hS5Flag, hS5S]
    have hR5 : rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s5.store) = s := by
      rw [hWords5]
      exact hRebuildOf _ _ rfl rfl
    have hSt5 : step i (rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s5.store)) = step i s := by rw [hR5]
    have hS6R : s6.store cR = encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := by
      have hRed : s6.store cR = encodePSW ⟨.user,
          (step i (rebuildGuest q w hw hq decodePSW
            ([cFlag, cS].map s5.store))).psw.pc,
          ⟨cWin, (step i (rebuildGuest q w hw hq decodePSW
            ([cFlag, cS].map s5.store))).psw.rel.bound⟩⟩ := hWROut
      rw [hSt5] at hRed
      exact hRed
    have hS6frame : ∀ c, c ≠ cR → s6.store c = s5.store c := hWRFrame
    have hS6Rel : s6.psw.rel = entryPSW.rel := hWRRel.trans hS5Rel
    have hS6Mode : s6.psw.mode = .supervisor := hWRMode
    have hS6Flag : s6.store cFlag = encodePSW s.psw :=
      (hS6frame cFlag hFR).trans hS5Flag
    have hS6S : s6.store cS = s.store ⟨0, by omega⟩ :=
      (hS6frame cS hSR).trans hS5S
    have hS6Win : s6.store cWin = (step i s).store ⟨0, by omega⟩ :=
      (hS6frame cWin hWinR).trans hS5Win
    set s7 : MachineState q w := RunSeq Instr step (wFlag i) s6
    obtain ⟨hWFOut, hWFFrame, _, hWFMode, _⟩ :=
      (hWFlag i).2 s6 hS6Mode hS6Rel
    have hWords6 : [cFlag, cS].map s6.store =
        [encodePSW s.psw, s.store ⟨0, by omega⟩] := by
      show [s6.store cFlag, s6.store cS] = _
      rw [hS6Flag, hS6S]
    have hR6 : rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s6.store) = s := by
      rw [hWords6]
      exact hRebuildOf _ _ rfl rfl
    have hSt6 : step i (rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s6.store)) = step i s := by rw [hR6]
    have hS7Flag : s7.store cFlag = encodePSW (step i s).psw := by
      have hbb : s7.store cFlag = encodePSW (step i (rebuildGuest q w hw hq
        decodePSW ([cFlag, cS].map s6.store))).psw := hWFOut
      rw [hSt6] at hbb
      exact hbb
    have _ := hS7Flag
    have hS7frame : ∀ c, c ≠ cFlag → s7.store c = s6.store c := hWFFrame
    have hS7Mode : s7.psw.mode = .supervisor := hWFMode
    have hRFlag : cR ≠ cFlag := Ne.symm hFR
    have hS7R : s7.store cR = encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ :=
      (hS7frame cR hRFlag).trans hS6R
    have hS7Win : s7.store cWin = (step i s).store ⟨0, by omega⟩ :=
      (hS7frame cWin hWNe).trans hS6Win
    set s8 : MachineState q w := RunSeq Instr step retSeq s7
    have hU7 : Function.update s7.store cR (encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩) =
        s7.store := by
      rw [← hS7R]
      exact Function.update_eq_self cR s7.store
    have hS7fold : ⟨Function.update s7.store cR (encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩),
        s7.psw⟩ = s7 := by
      calc ⟨Function.update s7.store cR (encodePSW
            ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩),
            s7.psw⟩ = ⟨s7.store, s7.psw⟩ := by rw [hU7]
        _ = s7 := rfl
    have hRet := hRetSpec.2.2.2.2
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ s7 hS7Mode
    rw [hS7fold] at hRet
    obtain ⟨hS8Psw', hS8Store'⟩ := hRet
    have hS8Psw : s8.psw =
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ :=
      hS8Psw'
    have hS8Store : s8.store = s7.store := by
      have hhh := hS8Store'
      rw [hU7] at hhh
      exact hhh
    have hRel8 : s8.psw.rel = ⟨cWin, (step i s).psw.rel.bound⟩ := by
      rw [hS8Psw]
    have hRoutEq : mkRoutine Instr i copyBefore copyAfter allocator retSeq
        (classify i) = [i] ++ (sWin i ++ (wWin i ++ (wA i ++
        (allocator ++ (wR i ++ (wFlag i ++ retSeq)))))) := by
      rw [hBase, hCB, hCA]
      simp only [List.append_assoc]
    have hRun : RunSeq Instr step (mkRoutine Instr i copyBefore copyAfter
        allocator retSeq (classify i)) t0 = s8 := by
      rw [hRoutEq, hAppend, hAppend, hAppend, hAppend, hAppend, hAppend,
        hAppend, hRun1]
    have hS8Win : s8.store cWin = (step i s).store ⟨0, by omega⟩ := by
      rw [hS8Store]
      exact hS7Win
    have hVisEq : VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW
        cFlag cWin ⟨step i s, h'⟩) = VisibleMem q w hw s8 := by
      funext a
      by_cases ha : a = 0
      · subst ha
        have hG : AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag
            cWin ⟨step i s, h'⟩).psw.rel 0 := by
          show 0 ≤ ((step i s).psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
          omega
        have hH : AddressOk q s8.psw.rel 0 := by
          rw [hRel8]
          show 0 ≤ ((step i s).psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
          omega
        unfold VisibleMem
        rw [dite_eq_left hH, dite_eq_left hG]
        have eG : 0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw.rel.reloc : Nat) = (cWin : Nat) := by
          show 0 + (cWin : Nat) = (cWin : Nat)
          omega
        have hG0 : (⟨0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw.rel.reloc : Nat), hG.2⟩ : Fin q) = cWin :=
          Fin.ext eG
        have eH : 0 + (s8.psw.rel.reloc : Nat) = (cWin : Nat) := by
          rw [hRel8]
          show 0 + (cWin : Nat) = (cWin : Nat)
          omega
        have hH0 : (⟨0 + (s8.psw.rel.reloc : Nat), hH.2⟩ : Fin q) = cWin :=
          Fin.ext eH
        rw [hG0, hH0, hImgWin, hS8Win]
      · have hGn : ¬AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag
          cWin ⟨step i s, h'⟩).psw.rel a := by
          show ¬(a ≤ ((step i s).psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
          omega
        have hHn : ¬AddressOk q s8.psw.rel a := by
          rw [hRel8]
          show ¬(a ≤ ((step i s).psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
          omega
        unfold VisibleMem
        rw [dite_eq_right hHn, dite_eq_right hGn]
    have e87 : s8.store ⟨1, by omega⟩ = s7.store ⟨1, by omega⟩ := by
      rw [hS8Store]
    have e54 : s5.store ⟨1, by omega⟩ = s4.store ⟨1, by omega⟩ := by
      rw [hS5Store]
    have hS81 : s8.store ⟨1, by omega⟩ = encodePSW entryPSW :=
      e87.trans ((hS7frame _ h1F).trans ((hS6frame _ h1R).trans
        (e54.trans ((hS4frame _ h1A).trans ((hS3frame _ h1W).trans
          ((hS2frame _ h1S).trans ((hTrapHPres _ (by simp)).trans
            hT01)))))))
    refine ⟨?_, ?_, ?_⟩
    · rw [hRun, hImgPsw, hS8Psw]
    · rw [hRun]
      exact hVisEq
    · rw [hRun, hImg1, hS81]
  · have hNe : cA ≠ cR := hEq
    have hCase := hCompR.2 hNe i
    obtain ⟨hCB, hCA⟩ := hCase
    have _ : cS = cA := by
      rw [hScratchEq]
      simp only [pickScratch, ite_eq_right hNe]
    set s4 : MachineState q w := RunSeq Instr step (wR i) s3
    obtain ⟨hWROut, hWRFrame, hWRRel, hWRMode, _⟩ :=
      (hWR i).2 s3 hS3Mode hS3Rel
    have hWords3 : [cFlag, cS].map s3.store =
        [encodePSW s.psw, s.store ⟨0, by omega⟩] := by
      show [s3.store cFlag, s3.store cS] = _
      rw [hS3Flag, hS3S]
    have hR3 : rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s3.store) = s := by
      rw [hWords3]
      exact hRebuildOf _ _ rfl rfl
    have hSt3 : step i (rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s3.store)) = step i s := by rw [hR3]
    have hS4R : s4.store cR = encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := by
      have hRed : s4.store cR = encodePSW ⟨.user,
          (step i (rebuildGuest q w hw hq decodePSW
            ([cFlag, cS].map s3.store))).psw.pc,
          ⟨cWin, (step i (rebuildGuest q w hw hq decodePSW
            ([cFlag, cS].map s3.store))).psw.rel.bound⟩⟩ := hWROut
      rw [hSt3] at hRed
      exact hRed
    have hS4frame : ∀ c, c ≠ cR → s4.store c = s3.store c := hWRFrame
    have hS4Rel : s4.psw.rel = entryPSW.rel := hWRRel.trans hS3Rel
    have hS4Mode : s4.psw.mode = .supervisor := hWRMode
    have hS4Flag : s4.store cFlag = encodePSW s.psw :=
      (hS4frame cFlag hFR).trans hS3Flag
    have hS4S : s4.store cS = s.store ⟨0, by omega⟩ :=
      (hS4frame cS hSR).trans hS3S
    have hS4Win : s4.store cWin = (step i s).store ⟨0, by omega⟩ :=
      (hS4frame cWin hWinR).trans hS3Win
    set s5 : MachineState q w := RunSeq Instr step (wFlag i) s4
    obtain ⟨hWFOut, hWFFrame, hWFRel, hWFMode, _⟩ :=
      (hWFlag i).2 s4 hS4Mode hS4Rel
    have hWords4 : [cFlag, cS].map s4.store =
        [encodePSW s.psw, s.store ⟨0, by omega⟩] := by
      show [s4.store cFlag, s4.store cS] = _
      rw [hS4Flag, hS4S]
    have hR4 : rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s4.store) = s := by
      rw [hWords4]
      exact hRebuildOf _ _ rfl rfl
    have hSt4 : step i (rebuildGuest q w hw hq decodePSW
        ([cFlag, cS].map s4.store)) = step i s := by rw [hR4]
    have hS5Flag : s5.store cFlag = encodePSW (step i s).psw := by
      have hbb : s5.store cFlag = encodePSW (step i (rebuildGuest q w hw hq
        decodePSW ([cFlag, cS].map s4.store))).psw := hWFOut
      rw [hSt4] at hbb
      exact hbb
    have _ := hS5Flag
    have hS5frame : ∀ c, c ≠ cFlag → s5.store c = s4.store c := hWFFrame
    have hS5Rel : s5.psw.rel = entryPSW.rel := hWFRel.trans hS4Rel
    have hS5Mode : s5.psw.mode = .supervisor := hWFMode
    have hRFlag : cR ≠ cFlag := Ne.symm hFR
    have hS5R : s5.store cR = encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ :=
      (hS5frame cR hRFlag).trans hS4R
    have hS5Win : s5.store cWin = (step i s).store ⟨0, by omega⟩ :=
      (hS5frame cWin hWNe).trans hS4Win
    set s6 : MachineState q w := RunSeq Instr step (wA i) s5
    obtain ⟨hWAOut, hWAFrame, _, hWAMode, _⟩ :=
      (hWA i).2 s5 hS5Mode hS5Rel
    have hS6A : s6.store cA = encodeReloc entryPSW.rel := hWAOut
    have hS6frame : ∀ c, c ≠ cA → s6.store c = s5.store c := hWAFrame
    have hS6Mode : s6.psw.mode = .supervisor := hWAMode
    have hRNeA : cR ≠ cA := Ne.symm hNe
    have hS6R : s6.store cR = encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ :=
      (hS6frame cR hRNeA).trans hS5R
    have hS6Win : s6.store cWin = (step i s).store ⟨0, by omega⟩ :=
      (hS6frame cWin hWinA).trans hS5Win
    set s7 : MachineState q w := RunSeq Instr step allocator s6
    have hU6 : Function.update s6.store cA (encodeReloc entryPSW.rel) =
        s6.store := by
      rw [← hS6A]
      exact Function.update_eq_self cA s6.store
    have hS6fold : ⟨Function.update s6.store cA (encodeReloc entryPSW.rel),
        s6.psw⟩ = s6 := by
      calc ⟨Function.update s6.store cA (encodeReloc entryPSW.rel),
            s6.psw⟩ = ⟨s6.store, s6.psw⟩ := by rw [hU6]
        _ = s6 := rfl
    have hAlloc := hAllocSpec.2.2.2.2 entryPSW.rel s6 hS6Mode
    rw [hS6fold] at hAlloc
    obtain ⟨_, hS7Mode', hS7Store'⟩ := hAlloc
    have hS7Mode : s7.psw.mode = .supervisor := hS7Mode'
    have hS7Store : s7.store = s6.store := by
      have hhh := hS7Store'
      rw [hU6] at hhh
      exact hhh
    have hS7R : s7.store cR = encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ := by
      rw [hS7Store]
      exact hS6R
    have hS7Win : s7.store cWin = (step i s).store ⟨0, by omega⟩ := by
      rw [hS7Store]
      exact hS6Win
    set s8 : MachineState q w := RunSeq Instr step retSeq s7
    have hU7 : Function.update s7.store cR (encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩) =
        s7.store := by
      rw [← hS7R]
      exact Function.update_eq_self cR s7.store
    have hS7fold : ⟨Function.update s7.store cR (encodePSW
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩),
        s7.psw⟩ = s7 := by
      calc ⟨Function.update s7.store cR (encodePSW
            ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩),
            s7.psw⟩ = ⟨s7.store, s7.psw⟩ := by rw [hU7]
        _ = s7 := rfl
    have hRet := hRetSpec.2.2.2.2
      ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ s7 hS7Mode
    rw [hS7fold] at hRet
    obtain ⟨hS8Psw', hS8Store'⟩ := hRet
    have hS8Psw : s8.psw =
        ⟨.user, (step i s).psw.pc, ⟨cWin, (step i s).psw.rel.bound⟩⟩ :=
      hS8Psw'
    have hS8Store : s8.store = s7.store := by
      have hhh := hS8Store'
      rw [hU7] at hhh
      exact hhh
    have hRel8 : s8.psw.rel = ⟨cWin, (step i s).psw.rel.bound⟩ := by
      rw [hS8Psw]
    have hRoutEq : mkRoutine Instr i copyBefore copyAfter allocator retSeq
        (classify i) = [i] ++ (sWin i ++ (wWin i ++ (wR i ++
        (wFlag i ++ (wA i ++ (allocator ++ ([] ++ retSeq))))))) := by
      rw [hBase, hCB, hCA]
      simp only [List.append_assoc]
    have hRun : RunSeq Instr step (mkRoutine Instr i copyBefore copyAfter
        allocator retSeq (classify i)) t0 = s8 := by
      rw [hRoutEq, hAppend, hAppend, hAppend, hAppend, hAppend, hAppend,
        hAppend, hAppend, hRun1, hRunNil]
    have hS8Win : s8.store cWin = (step i s).store ⟨0, by omega⟩ := by
      rw [hS8Store]
      exact hS7Win
    have hVisEq : VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW
        cFlag cWin ⟨step i s, h'⟩) = VisibleMem q w hw s8 := by
      funext a
      by_cases ha : a = 0
      · subst ha
        have hG : AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag
            cWin ⟨step i s, h'⟩).psw.rel 0 := by
          show 0 ≤ ((step i s).psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
          omega
        have hH : AddressOk q s8.psw.rel 0 := by
          rw [hRel8]
          show 0 ≤ ((step i s).psw.rel.bound : Nat) ∧ 0 + (cWin : Nat) < q
          omega
        unfold VisibleMem
        rw [dite_eq_left hH, dite_eq_left hG]
        have eG : 0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw.rel.reloc : Nat) = (cWin : Nat) := by
          show 0 + (cWin : Nat) = (cWin : Nat)
          omega
        have hG0 : (⟨0 + ((mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw.rel.reloc : Nat), hG.2⟩ : Fin q) = cWin :=
          Fin.ext eG
        have eH : 0 + (s8.psw.rel.reloc : Nat) = (cWin : Nat) := by
          rw [hRel8]
          show 0 + (cWin : Nat) = (cWin : Nat)
          omega
        have hH0 : (⟨0 + (s8.psw.rel.reloc : Nat), hH.2⟩ : Fin q) = cWin :=
          Fin.ext eH
        rw [hG0, hH0, hImgWin, hS8Win]
      · have hGn : ¬AddressOk q (mkToHost q w hw hq entryPSW encodePSW cFlag
          cWin ⟨step i s, h'⟩).psw.rel a := by
          show ¬(a ≤ ((step i s).psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
          omega
        have hHn : ¬AddressOk q s8.psw.rel a := by
          rw [hRel8]
          show ¬(a ≤ ((step i s).psw.rel.bound : Nat) ∧ a + (cWin : Nat) < q)
          omega
        unfold VisibleMem
        rw [dite_eq_right hHn, dite_eq_right hGn]
    have e87 : s8.store ⟨1, by omega⟩ = s7.store ⟨1, by omega⟩ := by
      rw [hS8Store]
    have e76 : s7.store ⟨1, by omega⟩ = s6.store ⟨1, by omega⟩ := by
      rw [hS7Store]
    have hS81 : s8.store ⟨1, by omega⟩ = encodePSW entryPSW :=
      e87.trans (e76.trans ((hS6frame _ h1A).trans
        ((hS5frame _ h1F).trans ((hS4frame _ h1R).trans
          ((hS3frame _ h1W).trans ((hS2frame _ h1S).trans
            ((hTrapHPres _ (by simp)).trans hT01)))))))
    refine ⟨?_, ?_, ?_⟩
    · rw [hRun, hImgPsw, hS8Psw]
    · rw [hRun]
      exact hVisEq
    · rw [hRun, hImg1, hS81]

/-- Sensitive-path supervisor-execution subgap: routine prefixes stay in
    supervisor mode from a trap landing on the shared entry. -/
private theorem pgb_sens4_gap_supexec (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (allocator : List Instr) (encodeReloc : RelocBounds q → Fin w)
    (hAllocSpec : allocator ≠ [] ∧ cA.val ≠ 0 ∧ cA.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        AllPrefixesSupervisor Instr step allocator s) ∧
      ∀ (r : RelocBounds q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.rel = r ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.mode =
          .supervisor ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).store =
          Function.update s.store cA (encodeReloc r))
    (retSeq : List Instr)
    (hRetSpec : retSeq ≠ [] ∧ cR.val ≠ 0 ∧ cR.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        ProperPrefixesSupervisor Instr step retSeq s) ∧
      ∀ (p : PSW q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).psw = p ∧
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).store =
          Function.update s.store cR (encodePSW p))
    (hEntryMode : entryPSW.mode = .supervisor)
    (hEntryRel : (entryPSW.rel.reloc : Nat) = 0)
    (hEntryBound : (entryPSW.rel.bound : Nat) = q - 1)
    (hEntryLand : (∀ p, decodePSW (encodePSW p) = p) →
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW)
    (cS : Fin q)
    (hScratchEq : cS = pickScratch q hRoom cA cR cFlag cWin)
    (hScratchDistinct : cS.val ≠ 0 ∧ cS.val ≠ 1 ∧ cS ≠ cFlag ∧
      cS ≠ cWin ∧ cS ≠ cR)
    (sWin wWin wR wFlag wA copyBefore copyAfter : Instr → List Instr)
    (hCompR : (cA = cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wA i ∧
        copyAfter i = wR i ++ wFlag i) ∧
      (cA ≠ cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i ∧
        copyAfter i = []))
    (hSWin : ∀ (i : Instr), (sWin i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (sWin i) s).store cS =
          (fun words : List (Fin w) => readWindowWord w hw words)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cS →
          (RunSeq Instr step (sWin i) s).store c = s.store c) ∧
        (RunSeq Instr step (sWin i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (sWin i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (sWin i) s)
    (hWWin : ∀ (i : Instr), (wWin i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wWin i) s).store cWin =
          (fun words : List (Fin w) => (step i
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step (wWin i) s).store c = s.store c) ∧
        (RunSeq Instr step (wWin i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wWin i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wWin i) s)
    (hWR : ∀ (i : Instr), (wR i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wR i) s).store cR =
          (fun words : List (Fin w) =>
            let g := step i (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step (wR i) s).store c = s.store c) ∧
        (RunSeq Instr step (wR i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wR i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wR i) s)
    (hWFlag : ∀ (i : Instr), (wFlag i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wFlag i) s).store cFlag =
          (fun words : List (Fin w) => encodePSW (step i
            (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step (wFlag i) s).store c = s.store c) ∧
        (RunSeq Instr step (wFlag i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wFlag i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wFlag i) s)
    (hWA : ∀ (i : Instr), (wA i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wA i) s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step (wA i) s).store c = s.store c) ∧
        (RunSeq Instr step (wA i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wA i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wA i) s)
    (classify : Instr → Bool)
    (hClassifySens : ∀ (i : Instr),
      ¬Innocuous q w hq hw Instr step MemTrap i → classify i = true)
    (dA dWin dR dFlag copyDispBefore copyDispAfter : List Instr)
    (hCompD : copyDispBefore = dA ++ dWin ∧ copyDispAfter = dR ++ dFlag)
    (hDA : dA ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dA s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step dA s).store c = s.store c) ∧
        (RunSeq Instr step dA s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dA s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dA s)
    (hDWin : dWin ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dWin s).store cWin =
          (fun words : List (Fin w) => (emuTrap q w hq encodePSW decodePSW
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step dWin s).store c = s.store c) ∧
        (RunSeq Instr step dWin s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dWin s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dWin s)
    (hDR : dR ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dR s).store cR =
          (fun words : List (Fin w) =>
            let g := emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step dR s).store c = s.store c) ∧
        (RunSeq Instr step dR s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dR s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dR s)
    (hDFlag : dFlag ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dFlag s).store cFlag =
          (fun words : List (Fin w) => encodePSW (emuTrap q w hq encodePSW
            decodePSW (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step dFlag s).store c = s.store c) ∧
        (RunSeq Instr step dFlag s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dFlag s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dFlag s)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hSensSubsetPriv : ∀ (i : Instr),
      Sensitive q w hq hw Instr step MemTrap i →
        Privileged q w hq Instr step MemTrap encodePSW decodePSW i)
    : SupervisorExecution q w hq Instr step encodePSW decodePSW entryPSW
        (mkControl Instr classify copyBefore copyAfter copyDispBefore
          copyDispAfter allocator retSeq) := by
  have _ := hRoom
  have _ := hCells
  have _ := hEntryRel
  have _ := hEntryBound
  have _ := hScratchEq
  have _ := hScratchDistinct
  have _ := hClassifySens
  have _ := hTrap
  have _ := hLocal
  have _ := hSensSubsetPriv
  have hAppend : ∀ (a b : List Instr) (t : MachineState q w),
      RunSeq Instr step (a ++ b) t =
        RunSeq Instr step b (RunSeq Instr step a t) := by
    intro a b t
    unfold RunSeq
    rw [List.foldl_append]
  have hAllProp : ∀ (prog : List Instr) (t : MachineState q w),
      AllPrefixesSupervisor Instr step prog t →
      ProperPrefixesSupervisor Instr step prog t := by
    intro prog t hAll pre suf hEq _
    exact hAll pre suf hEq
  have hComp : ∀ (a : List Instr) (b : List Instr) (t : MachineState q w),
      ProperPrefixesSupervisor Instr step a t →
      (RunSeq Instr step a t).psw.mode = .supervisor →
      ProperPrefixesSupervisor Instr step b (RunSeq Instr step a t) →
      ProperPrefixesSupervisor Instr step (a ++ b) t := by
    intro a
    induction a with
    | nil =>
        intro b _ _ _ hB pre suf hEq hNe
        have hEq' : b = pre ++ suf := hEq
        exact hB pre suf hEq' hNe
    | cons hd tl ih =>
        intro b t hA hFull hB pre suf hEq hNe
        cases pre with
        | nil =>
            have h := hA [] (hd :: tl) rfl (by simp)
            exact h
        | cons ph pt =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            obtain ⟨rfl, hEq2⟩ := hEq
            have hA' : ProperPrefixesSupervisor Instr step tl (step hd t) := by
              intro pre' suf' hEq' hNe'
              have h := hA (hd :: pre') suf' (by rw [hEq', List.cons_append]) hNe'
              exact h
            have hFull' : (RunSeq Instr step tl (step hd t)).psw.mode =
                .supervisor := hFull
            have hB' : ProperPrefixesSupervisor Instr step b
                (RunSeq Instr step tl (step hd t)) := hB
            have h := ih b (step hd t) hA' hFull' hB' pt suf hEq2 hNe
            exact h
  unfold SupervisorExecution
  intro _ i s h1 hTrapS
  have hLand : (step i s).psw = entryPSW := hEntryLand hCodec i s h1 hTrapS
  set s1 : MachineState q w := step i s
  set s2 : MachineState q w := RunSeq Instr step dA s1
  set s3 : MachineState q w := RunSeq Instr step dWin s2
  set s4 : MachineState q w := RunSeq Instr step allocator s3
  set s5 : MachineState q w := RunSeq Instr step dR s4
  set s6 : MachineState q w := RunSeq Instr step dFlag s5
  have hS1Mode : s1.psw.mode = .supervisor := by
    rw [hLand]
    exact hEntryMode
  have hS1Rel : s1.psw.rel = entryPSW.rel := by rw [hLand]
  have hWinA : cWin ≠ cA := hDistinct.2.2.2.2.2.2.2.1
  have hAWin : cA ≠ cWin := Ne.symm hWinA
  obtain ⟨hDAout, _, hDArel, hDAmode, hDAprop⟩ :=
    hDA.2 s1 hS1Mode hS1Rel
  have hS2Mode : s2.psw.mode = .supervisor := hDAmode
  have hS2Rel : s2.psw.rel = entryPSW.rel := hDArel.trans hS1Rel
  have hS2A : s2.store cA = encodeReloc entryPSW.rel := hDAout
  obtain ⟨_, hDWinFrame, _, hDWinMode, hDWinProp⟩ :=
    hDWin.2 s2 hS2Mode hS2Rel
  have hS3Mode : s3.psw.mode = .supervisor := hDWinMode
  have hS3A : s3.store cA = encodeReloc entryPSW.rel :=
    (hDWinFrame cA hAWin).trans hS2A
  have hU3 : Function.update s3.store cA (encodeReloc entryPSW.rel) =
      s3.store := by
    rw [← hS3A]
    exact Function.update_eq_self cA s3.store
  have hS3fold : ⟨Function.update s3.store cA (encodeReloc entryPSW.rel),
      s3.psw⟩ = s3 := by
    calc ⟨Function.update s3.store cA (encodeReloc entryPSW.rel), s3.psw⟩
        = ⟨s3.store, s3.psw⟩ := by rw [hU3]
      _ = s3 := rfl
  have hAlloc := hAllocSpec.2.2.2.2 entryPSW.rel s3 hS3Mode
  rw [hS3fold] at hAlloc
  obtain ⟨hS4Rel, hS4Mode, _⟩ := hAlloc
  obtain ⟨_, _, hDRrel, hDRmode, hDRprop⟩ :=
    hDR.2 s4 hS4Mode hS4Rel
  have hS5Mode : s5.psw.mode = .supervisor := hDRmode
  have hS5Rel : s5.psw.rel = entryPSW.rel := hDRrel.trans hS4Rel
  obtain ⟨_, _, _, hDFlagMode, hDFlagProp⟩ :=
    hDFlag.2 s5 hS5Mode hS5Rel
  have hS6Mode : s6.psw.mode = .supervisor := hDFlagMode
  have hDisp : mkDispatcher Instr copyDispBefore copyDispAfter allocator
      retSeq = dA ++ (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq)))) := by
    unfold mkDispatcher
    rw [hCompD.1, hCompD.2]
    simp only [List.append_assoc]
  have hAllocProp : ProperPrefixesSupervisor Instr step allocator s3 :=
    hAllProp allocator s3 (hAllocSpec.2.2.2.1 s3 hS3Mode)
  have hRetProp : ProperPrefixesSupervisor Instr step retSeq s6 :=
    hRetSpec.2.2.2.1 s6 hS6Mode
  have hProp5 : ProperPrefixesSupervisor Instr step (dFlag ++ retSeq) s5 :=
    hComp dFlag retSeq s5 hDFlagProp hS6Mode hRetProp
  have hProp4 : ProperPrefixesSupervisor Instr step (dR ++ (dFlag ++ retSeq)) s4 :=
    hComp dR (dFlag ++ retSeq) s4 hDRprop hS5Mode hProp5
  have hProp3 : ProperPrefixesSupervisor Instr step
      (allocator ++ (dR ++ (dFlag ++ retSeq))) s3 :=
    hComp allocator (dR ++ (dFlag ++ retSeq)) s3 hAllocProp hS4Mode hProp4
  have hProp2 : ProperPrefixesSupervisor Instr step
      (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq)))) s2 :=
    hComp dWin (allocator ++ (dR ++ (dFlag ++ retSeq))) s2 hDWinProp hS3Mode hProp3
  have hProp1 : ProperPrefixesSupervisor Instr step
      (dA ++ (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq))))) s1 :=
    hComp dA (dWin ++ (allocator ++ (dR ++ (dFlag ++ retSeq)))) s1 hDAprop hS2Mode
      hProp2
  have hDispProp : ProperPrefixesSupervisor Instr step
      (mkControl Instr classify copyBefore copyAfter copyDispBefore
        copyDispAfter allocator retSeq).dispatcher s1 := by
    show ProperPrefixesSupervisor Instr step
      (mkDispatcher Instr copyDispBefore copyDispAfter allocator retSeq) s1
    rw [hDisp]
    exact hProp1
  have hAllocAll : AllPrefixesSupervisor Instr step
      (mkControl Instr classify copyBefore copyAfter copyDispBefore
        copyDispAfter allocator retSeq).allocator s1 :=
    hAllocSpec.2.2.2.1 s1 hS1Mode
  have hRout : ∀ (j : Instr), ProperPrefixesSupervisor Instr step
      (((mkControl Instr classify copyBefore copyAfter copyDispBefore
        copyDispAfter allocator retSeq).routine j).drop 1) s1 := by
    intro j
    cases hc : classify j
    · have hRj : (mkControl Instr classify copyBefore copyAfter
            copyDispBefore copyDispAfter allocator retSeq).routine j = [j] := by
        simp only [mkControl, mkRoutine, hc]
      rw [hRj]
      have hnil : ([j].drop 1) = ([] : List Instr) := rfl
      rw [hnil]
      intro pre suf hEq hNe
      have hEq2 : pre ++ suf = ([] : List Instr) := hEq.symm
      cases pre with
      | nil =>
          cases suf with
          | nil => exact absurd rfl hNe
          | cons _ _ => simp at hEq2
      | cons _ _ => simp at hEq2
    · have hRj : (mkControl Instr classify copyBefore copyAfter
            copyDispBefore copyDispAfter allocator retSeq).routine j =
            [j] ++ copyBefore j ++ allocator ++ copyAfter j ++ retSeq := by
        simp only [mkControl, mkRoutine, hc]
      rw [hRj]
      have hDrop : (([j] ++ copyBefore j ++ allocator ++ copyAfter j ++
          retSeq).drop 1) =
          copyBefore j ++ allocator ++ copyAfter j ++ retSeq := by
        rw [List.cons_append, List.nil_append]
        rfl
      rw [hDrop]
      by_cases hEq : cA = cR
      · obtain ⟨hBef, hAft⟩ := (hCompR.1 hEq) j
        rw [hBef, hAft]
        have hTail : (sWin j ++ wWin j ++ wA j) ++ allocator ++
            (wR j ++ wFlag j) ++ retSeq = sWin j ++ (wWin j ++ (wA j ++
            (allocator ++ (wR j ++ (wFlag j ++ retSeq))))) := by
          simp only [List.append_assoc]
        set r2 : MachineState q w := RunSeq Instr step (sWin j) s1
        set r3 : MachineState q w := RunSeq Instr step (wWin j) r2
        set r4 : MachineState q w := RunSeq Instr step (wA j) r3
        set r5 : MachineState q w := RunSeq Instr step allocator r4
        set r6 : MachineState q w := RunSeq Instr step (wR j) r5
        set r7 : MachineState q w := RunSeq Instr step (wFlag j) r6
        obtain ⟨_, hSWs⟩ := hSWin j
        obtain ⟨_, _, hSWrel, hSWmode, hSWprop⟩ := hSWs s1 hS1Mode hS1Rel
        have hr2Mode : r2.psw.mode = .supervisor := hSWmode
        have hr2Rel : r2.psw.rel = entryPSW.rel := hSWrel.trans hS1Rel
        obtain ⟨_, hWWs⟩ := hWWin j
        obtain ⟨_, _, hWWrel, hWWmode, hWWprop⟩ := hWWs r2 hr2Mode hr2Rel
        have hr3Mode : r3.psw.mode = .supervisor := hWWmode
        have hr3Rel : r3.psw.rel = entryPSW.rel := hWWrel.trans hr2Rel
        obtain ⟨_, hWAs⟩ := hWA j
        obtain ⟨hWAout, _, hWArel, hWAmode, hWAprop⟩ := hWAs r3 hr3Mode hr3Rel
        have hr4Mode : r4.psw.mode = .supervisor := hWAmode
        have hr4A : r4.store cA = encodeReloc entryPSW.rel := hWAout
        have hU4 : Function.update r4.store cA (encodeReloc entryPSW.rel) =
            r4.store := by
          rw [← hr4A]
          exact Function.update_eq_self cA r4.store
        have hr4fold : ⟨Function.update r4.store cA (encodeReloc entryPSW.rel),
            r4.psw⟩ = r4 := by
          calc ⟨Function.update r4.store cA (encodeReloc entryPSW.rel), r4.psw⟩
              = ⟨r4.store, r4.psw⟩ := by rw [hU4]
            _ = r4 := rfl
        have hAllocR := hAllocSpec.2.2.2.2 entryPSW.rel r4 hr4Mode
        rw [hr4fold] at hAllocR
        obtain ⟨hr5Rel, hr5Mode, _⟩ := hAllocR
        obtain ⟨_, hWRs⟩ := hWR j
        obtain ⟨_, _, hWRrel, hWRmode, hWRprop⟩ := hWRs r5 hr5Mode hr5Rel
        have hr6Mode : r6.psw.mode = .supervisor := hWRmode
        have hr6Rel : r6.psw.rel = entryPSW.rel := hWRrel.trans hr5Rel
        obtain ⟨_, hWFs⟩ := hWFlag j
        obtain ⟨_, _, _, hWFmode, hWFprop⟩ := hWFs r6 hr6Mode hr6Rel
        have hr7Mode : r7.psw.mode = .supervisor := hWFmode
        have hRetR : ProperPrefixesSupervisor Instr step retSeq r7 :=
          hRetSpec.2.2.2.1 r7 hr7Mode
        have hAllocRProp : ProperPrefixesSupervisor Instr step allocator r4 :=
          hAllProp allocator r4 (hAllocSpec.2.2.2.1 r4 hr4Mode)
        have hE6 : ProperPrefixesSupervisor Instr step (wFlag j ++ retSeq) r6 :=
          hComp (wFlag j) retSeq r6 hWFprop hr7Mode hRetR
        have hE5 : ProperPrefixesSupervisor Instr step
            (wR j ++ (wFlag j ++ retSeq)) r5 :=
          hComp (wR j) (wFlag j ++ retSeq) r5 hWRprop hr6Mode hE6
        have hE4 : ProperPrefixesSupervisor Instr step
            (allocator ++ (wR j ++ (wFlag j ++ retSeq))) r4 :=
          hComp allocator (wR j ++ (wFlag j ++ retSeq)) r4 hAllocRProp hr5Mode hE5
        have hE3 : ProperPrefixesSupervisor Instr step
            (wA j ++ (allocator ++ (wR j ++ (wFlag j ++ retSeq)))) r3 :=
          hComp (wA j) (allocator ++ (wR j ++ (wFlag j ++ retSeq))) r3 hWAprop
            hr4Mode hE4
        have hE2 : ProperPrefixesSupervisor Instr step
            (wWin j ++ (wA j ++ (allocator ++ (wR j ++ (wFlag j ++ retSeq)))))
            r2 :=
          hComp (wWin j) (wA j ++ (allocator ++ (wR j ++ (wFlag j ++ retSeq))))
            r2 hWWprop hr3Mode hE3
        have hE1 : ProperPrefixesSupervisor Instr step
            (sWin j ++ (wWin j ++ (wA j ++ (allocator ++ (wR j ++
              (wFlag j ++ retSeq)))))) s1 :=
          hComp (sWin j)
            (wWin j ++ (wA j ++ (allocator ++ (wR j ++ (wFlag j ++ retSeq)))))
            s1 hSWprop hr2Mode hE2
        rw [hTail]
        exact hE1
      · obtain ⟨hBef, hAft⟩ := (hCompR.2 hEq) j
        rw [hBef, hAft]
        have hTail : (sWin j ++ wWin j ++ wR j ++ wFlag j ++ wA j) ++
            allocator ++ [] ++ retSeq = sWin j ++ (wWin j ++ (wR j ++
            (wFlag j ++ (wA j ++ (allocator ++ retSeq))))) := by
          simp only [List.append_assoc, List.nil_append]
        set r2 : MachineState q w := RunSeq Instr step (sWin j) s1
        set r3 : MachineState q w := RunSeq Instr step (wWin j) r2
        set r4 : MachineState q w := RunSeq Instr step (wR j) r3
        set r5 : MachineState q w := RunSeq Instr step (wFlag j) r4
        set r6 : MachineState q w := RunSeq Instr step (wA j) r5
        set r7 : MachineState q w := RunSeq Instr step allocator r6
        obtain ⟨_, hSWs⟩ := hSWin j
        obtain ⟨_, _, hSWrel, hSWmode, hSWprop⟩ := hSWs s1 hS1Mode hS1Rel
        have hr2Mode : r2.psw.mode = .supervisor := hSWmode
        have hr2Rel : r2.psw.rel = entryPSW.rel := hSWrel.trans hS1Rel
        obtain ⟨_, hWWs⟩ := hWWin j
        obtain ⟨_, _, hWWrel, hWWmode, hWWprop⟩ := hWWs r2 hr2Mode hr2Rel
        have hr3Mode : r3.psw.mode = .supervisor := hWWmode
        have hr3Rel : r3.psw.rel = entryPSW.rel := hWWrel.trans hr2Rel
        obtain ⟨_, hWRs⟩ := hWR j
        obtain ⟨_, _, hWRrel, hWRmode, hWRprop⟩ := hWRs r3 hr3Mode hr3Rel
        have hr4Mode : r4.psw.mode = .supervisor := hWRmode
        have hr4Rel : r4.psw.rel = entryPSW.rel := hWRrel.trans hr3Rel
        obtain ⟨_, hWFs⟩ := hWFlag j
        obtain ⟨_, _, hWFrel, hWFmode, hWFprop⟩ := hWFs r4 hr4Mode hr4Rel
        have hr5Mode : r5.psw.mode = .supervisor := hWFmode
        have hr5Rel : r5.psw.rel = entryPSW.rel := hWFrel.trans hr4Rel
        obtain ⟨_, hWAs⟩ := hWA j
        obtain ⟨hWAout, _, _, hWAmode, hWAprop⟩ := hWAs r5 hr5Mode hr5Rel
        have hr6Mode : r6.psw.mode = .supervisor := hWAmode
        have hr6A : r6.store cA = encodeReloc entryPSW.rel := hWAout
        have hU6 : Function.update r6.store cA (encodeReloc entryPSW.rel) =
            r6.store := by
          rw [← hr6A]
          exact Function.update_eq_self cA r6.store
        have hr6fold : ⟨Function.update r6.store cA (encodeReloc entryPSW.rel),
            r6.psw⟩ = r6 := by
          calc ⟨Function.update r6.store cA (encodeReloc entryPSW.rel), r6.psw⟩
              = ⟨r6.store, r6.psw⟩ := by rw [hU6]
            _ = r6 := rfl
        have hAllocR := hAllocSpec.2.2.2.2 entryPSW.rel r6 hr6Mode
        rw [hr6fold] at hAllocR
        obtain ⟨hr7Rel, hr7Mode, _⟩ := hAllocR
        have hRetR : ProperPrefixesSupervisor Instr step retSeq r7 :=
          hRetSpec.2.2.2.1 r7 hr7Mode
        have hAllocRProp : ProperPrefixesSupervisor Instr step allocator r6 :=
          hAllProp allocator r6 (hAllocSpec.2.2.2.1 r6 hr6Mode)
        have hN6 : ProperPrefixesSupervisor Instr step (allocator ++ retSeq) r6 :=
          hComp allocator retSeq r6 hAllocRProp hr7Mode hRetR
        have hN5 : ProperPrefixesSupervisor Instr step
            (wA j ++ (allocator ++ retSeq)) r5 :=
          hComp (wA j) (allocator ++ retSeq) r5 hWAprop hr6Mode hN6
        have hN4 : ProperPrefixesSupervisor Instr step
            (wFlag j ++ (wA j ++ (allocator ++ retSeq))) r4 :=
          hComp (wFlag j) (wA j ++ (allocator ++ retSeq)) r4 hWFprop hr5Mode hN5
        have hN3 : ProperPrefixesSupervisor Instr step
            (wR j ++ (wFlag j ++ (wA j ++ (allocator ++ retSeq)))) r3 :=
          hComp (wR j) (wFlag j ++ (wA j ++ (allocator ++ retSeq))) r3 hWRprop
            hr4Mode hN4
        have hN2 : ProperPrefixesSupervisor Instr step
            (wWin j ++ (wR j ++ (wFlag j ++ (wA j ++ (allocator ++ retSeq)))))
            r2 :=
          hComp (wWin j)
            (wR j ++ (wFlag j ++ (wA j ++ (allocator ++ retSeq)))) r2 hWWprop
            hr3Mode hN3
        have hN1 : ProperPrefixesSupervisor Instr step
            (sWin j ++ (wWin j ++ (wR j ++ (wFlag j ++ (wA j ++
              (allocator ++ retSeq)))))) s1 :=
          hComp (sWin j)
            (wWin j ++ (wR j ++ (wFlag j ++ (wA j ++ (allocator ++ retSeq)))))
            s1 hSWprop hr2Mode hN2
        rw [hTail]
        exact hN1
  exact ⟨hLand, hS1Mode, hDispProp, hAllocAll, hRout⟩

/-- Gap 3 (sensitive path), why true: sensitive instructions trap in user mode
    into interpretive routines that emulate the guest step on the flag/window
    reconstruction; allocator presence in every routine gives resource
    control; copy, allocator, and return prefix discipline, from a trap
    landing on the shared entry, gives supervisor execution. -/
private theorem gapSensitive (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (entryPSW : PSW q)
    (cA cR cFlag cWin : Fin q)
    (hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR)
    (hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR)
    (allocator : List Instr) (encodeReloc : RelocBounds q → Fin w)
    (hAllocSpec : allocator ≠ [] ∧ cA.val ≠ 0 ∧ cA.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        AllPrefixesSupervisor Instr step allocator s) ∧
      ∀ (r : RelocBounds q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.rel = r ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).psw.mode =
          .supervisor ∧
        (RunSeq Instr step allocator
          ⟨Function.update s.store cA (encodeReloc r), s.psw⟩).store =
          Function.update s.store cA (encodeReloc r))
    (retSeq : List Instr)
    (hRetSpec : retSeq ≠ [] ∧ cR.val ≠ 0 ∧ cR.val ≠ 1 ∧
      (∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        ProperPrefixesSupervisor Instr step retSeq s) ∧
      ∀ (p : PSW q) (s : MachineState q w),
        s.psw.mode = .supervisor →
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).psw = p ∧
        (RunSeq Instr step retSeq
          ⟨Function.update s.store cR (encodePSW p), s.psw⟩).store =
          Function.update s.store cR (encodePSW p))
    (hEntryMode : entryPSW.mode = .supervisor)
    (hEntryRel : (entryPSW.rel.reloc : Nat) = 0)
    (hEntryBound : (entryPSW.rel.bound : Nat) = q - 1)
    (hEntryLand : (∀ p, decodePSW (encodePSW p) = p) →
      ∀ (i : Instr) (s : MachineState q w),
        s.store ⟨1, by omega⟩ = encodePSW entryPSW →
        TrapsAt q w hq Instr step encodePSW decodePSW i s →
        (step i s).psw = entryPSW)
    (cS : Fin q)
    (hScratchEq : cS = pickScratch q hRoom cA cR cFlag cWin)
    (hScratchDistinct : cS.val ≠ 0 ∧ cS.val ≠ 1 ∧ cS ≠ cFlag ∧
      cS ≠ cWin ∧ cS ≠ cR)
    (sWin wWin wR wFlag wA copyBefore copyAfter : Instr → List Instr)
    (hCompR : (cA = cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wA i ∧
        copyAfter i = wR i ++ wFlag i) ∧
      (cA ≠ cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i ∧
        copyAfter i = []))
    (hSWin : ∀ (i : Instr), (sWin i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (sWin i) s).store cS =
          (fun words : List (Fin w) => readWindowWord w hw words)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cS →
          (RunSeq Instr step (sWin i) s).store c = s.store c) ∧
        (RunSeq Instr step (sWin i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (sWin i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (sWin i) s)
    (hWWin : ∀ (i : Instr), (wWin i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wWin i) s).store cWin =
          (fun words : List (Fin w) => (step i
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step (wWin i) s).store c = s.store c) ∧
        (RunSeq Instr step (wWin i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wWin i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wWin i) s)
    (hWR : ∀ (i : Instr), (wR i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wR i) s).store cR =
          (fun words : List (Fin w) =>
            let g := step i (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step (wR i) s).store c = s.store c) ∧
        (RunSeq Instr step (wR i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wR i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wR i) s)
    (hWFlag : ∀ (i : Instr), (wFlag i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wFlag i) s).store cFlag =
          (fun words : List (Fin w) => encodePSW (step i
            (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cS].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step (wFlag i) s).store c = s.store c) ∧
        (RunSeq Instr step (wFlag i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wFlag i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wFlag i) s)
    (hWA : ∀ (i : Instr), (wA i) ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step (wA i) s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step (wA i) s).store c = s.store c) ∧
        (RunSeq Instr step (wA i) s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step (wA i) s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step (wA i) s)
    (classify : Instr → Bool)
    (hClassifySens : ∀ (i : Instr),
      ¬Innocuous q w hq hw Instr step MemTrap i → classify i = true)
    (dA dWin dR dFlag copyDispBefore copyDispAfter : List Instr)
    (hCompD : copyDispBefore = dA ++ dWin ∧ copyDispAfter = dR ++ dFlag)
    (hDA : dA ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dA s).store cA =
          (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cA →
          (RunSeq Instr step dA s).store c = s.store c) ∧
        (RunSeq Instr step dA s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dA s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dA s)
    (hDWin : dWin ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dWin s).store cWin =
          (fun words : List (Fin w) => (emuTrap q w hq encodePSW decodePSW
            (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cWin →
          (RunSeq Instr step dWin s).store c = s.store c) ∧
        (RunSeq Instr step dWin s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dWin s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dWin s)
    (hDR : dR ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dR s).store cR =
          (fun words : List (Fin w) =>
            let g := emuTrap q w hq encodePSW decodePSW (rebuildGuest q w hw hq decodePSW words)
            encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cR →
          (RunSeq Instr step dR s).store c = s.store c) ∧
        (RunSeq Instr step dR s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dR s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dR s)
    (hDFlag : dFlag ≠ [] ∧
      ∀ (s : MachineState q w),
        s.psw.mode = .supervisor →
        s.psw.rel = entryPSW.rel →
        (RunSeq Instr step dFlag s).store cFlag =
          (fun words : List (Fin w) => encodePSW (emuTrap q w hq encodePSW
            decodePSW (rebuildGuest q w hw hq decodePSW words)).psw)
            ([cFlag, cWin].map s.store) ∧
        (∀ (c : Fin q), c ≠ cFlag →
          (RunSeq Instr step dFlag s).store c = s.store c) ∧
        (RunSeq Instr step dFlag s).psw.rel = s.psw.rel ∧
        (RunSeq Instr step dFlag s).psw.mode = .supervisor ∧
        ProperPrefixesSupervisor Instr step dFlag s)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hSensSubsetPriv : ∀ (i : Instr),
      Sensitive q w hq hw Instr step MemTrap i →
        Privileged q w hq Instr step MemTrap encodePSW decodePSW i)
    : (∀ (i : Instr), ¬Innocuous q w hq hw Instr step MemTrap i →
        ∀ (s : MachineState q w) (h : WindowSupported q w hw 1 s)
          (h' : WindowSupported q w hw 1 (step i s)),
          ¬MemTrap i s →
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).psw =
            (RunSeq Instr step (mkRoutine Instr i copyBefore copyAfter
              allocator retSeq (classify i)) (mkToHost q w hw hq entryPSW
              encodePSW cFlag cWin ⟨s, h⟩)).psw ∧
          VisibleMem q w hw (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
              ⟨step i s, h'⟩) =
            VisibleMem q w hw (RunSeq Instr step (mkRoutine Instr i
              copyBefore copyAfter allocator retSeq (classify i)) (mkToHost
              q w hw hq entryPSW encodePSW cFlag cWin ⟨s, h⟩)) ∧
          (mkToHost q w hw hq entryPSW encodePSW cFlag cWin
            ⟨step i s, h'⟩).store ⟨1, by omega⟩ =
            (RunSeq Instr step (mkRoutine Instr i copyBefore copyAfter
              allocator retSeq (classify i)) (mkToHost q w hw hq entryPSW
              encodePSW cFlag cWin ⟨s, h⟩)).store ⟨1, by omega⟩) ∧
      ResourceControl q w hq Instr step MemTrap encodePSW decodePSW
        (mkControl Instr classify copyBefore copyAfter copyDispBefore
          copyDispAfter allocator retSeq) ∧
      SupervisorExecution q w hq Instr step encodePSW decodePSW entryPSW
        (mkControl Instr classify copyBefore copyAfter copyDispBefore
          copyDispAfter allocator retSeq) := by
  refine ⟨?_, ?_, ?_⟩
  · exact pgb_sens4_gap_commute q w hq hw hRoom Instr step MemTrap encodePSW decodePSW entryPSW cA
      cR cFlag cWin hCells hDistinct allocator encodeReloc hAllocSpec retSeq hRetSpec hEntryMode
      hEntryRel hEntryBound hEntryLand cS hScratchEq hScratchDistinct sWin wWin wR wFlag wA
      copyBefore copyAfter hCompR hSWin hWWin hWR hWFlag hWA classify hClassifySens copyDispBefore
      copyDispAfter hCodec hTrap hLocal hSensSubsetPriv
  · refine ⟨hAllocSpec.1, fun i hSens s hMode => ?_⟩
    have hNotInn : ¬Innocuous q w hq hw Instr step MemTrap i :=
      fun h => h (Or.inl hSens)
    have hClass := hClassifySens i hNotInn
    have hRout : (mkControl Instr classify copyBefore copyAfter copyDispBefore
        copyDispAfter allocator retSeq).routine i =
        ([i] ++ copyBefore i) ++ allocator ++ (copyAfter i ++ retSeq) := by
      simp only [mkControl, mkRoutine, hClass, List.append_assoc]
    by_cases hMem : MemTrap i s
    · exact ⟨hTrap.1 i s hMem, [i] ++ copyBefore i, copyAfter i ++ retSeq,
        hRout⟩
    · let sSup : MachineState q w :=
        ⟨s.store, ⟨.supervisor, s.psw.pc, s.psw.rel⟩⟩
      have hIff : MemTrap i sSup ↔ MemTrap i s :=
        hTrap.2.2 i sSup s rfl hMode rfl rfl rfl
      have hMemSup : ¬MemTrap i sSup := fun h => hMem (hIff.mp h)
      have hSens' : Sensitive q w hq hw Instr step MemTrap i := Or.inl hSens
      obtain ⟨hTrapU, _⟩ := hSensSubsetPriv i hSens' sSup s rfl hMode rfl
        rfl rfl hMemSup hMem
      exact ⟨hTrapU, [i] ++ copyBefore i, copyAfter i ++ retSeq, hRout⟩
  · exact pgb_sens4_gap_supexec q w hq hw hRoom Instr step MemTrap encodePSW decodePSW entryPSW cA
      cR cFlag cWin hCells hDistinct allocator encodeReloc hAllocSpec retSeq hRetSpec hEntryMode
      hEntryRel hEntryBound hEntryLand cS hScratchEq hScratchDistinct sWin wWin wR wFlag wA
      copyBefore copyAfter hCompR hSWin hWWin hWR hWFlag hWA classify hClassifySens dA dWin dR
      dFlag copyDispBefore copyDispAfter hCompD hDA hDWin hDR hDFlag hCodec hTrap hLocal
      hSensSubsetPriv

/-- Restricted sufficiency construction: when sensitive instructions are
privileged, the PSW codec is lawful (`hCodec`), every memory trap has the
cell-0/cell-1 shape, and whether a step memory-traps depends neither on the
mode nor on where a window that fits in memory is relocated (`hTrap`), steps
are local to the accessible section (`hLocal`), dispatcher, allocator, return,
and table lookup are expressible, and memory has at least six cells (`hRoom`),
a window virtual machine monitor (in the sense of `ExistsWindowVMM`) may be
constructed. The equivalence obtained covers one-cell-window guest
states, one guest step at a time; it is not the full equivalence
property of Popek and Goldberg's Theorem 1. -/
theorem popek_goldberg_window_construction (q w : Nat) (hq : 2 ≤ q) (hw : 0 < w)
    (hRoom : 6 ≤ q)
    (Instr : Type)
    (step : ∀ {q : Nat}, Instr → MachineState q w → MachineState q w)
    (MemTrap : Instr → MachineState q w → Prop)
    (encodePSW : PSW q → Fin w) (decodePSW : Fin w → PSW q)
    (hCodec : ∀ p, decodePSW (encodePSW p) = p)
    (hTrap : TrapCellDiscipline q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hLocal : StepLocality q w hq hw Instr step MemTrap encodePSW decodePSW)
    (hDispTable : DispatcherTableExpressible q w hq Instr step encodePSW decodePSW)
    (hAlloc : AllocatorExpressible q w Instr step)
    (hReturn : ReturnExpressible q w Instr step encodePSW)
    (hSensSubsetPriv : ∀ (i : Instr),
      Sensitive q w hq hw Instr step MemTrap i →
        Privileged q w hq Instr step MemTrap encodePSW decodePSW i)
    : ExistsWindowVMM q w hq hw Instr step MemTrap encodePSW decodePSW := by
  obtain ⟨entryPSW, hEntryMode, hEntryRel, hEntryBound, hEntryLand,
    hTable⟩ := hDispTable
  obtain ⟨allocator, cA, encodeReloc, hAllocNe, hcA0, hcA1, hAllocPre,
    hAllocBody⟩ := hAlloc
  obtain ⟨retSeq, cR, hRetNe, hcR0, hcR1, hRetPre, hRetBody⟩ := hReturn
  have hWin : (pickWindow q hRoom cA cR).val ≠ 0 ∧
      (pickWindow q hRoom cA cR).val ≠ 1 ∧
      pickWindow q hRoom cA cR ≠ cA ∧ pickWindow q hRoom cA cR ≠ cR := by
    simp only [pickWindow]
    split_ifs with h1 h2 h3
    · exact ⟨by simp, by simp, h1.1, h1.2⟩
    · exact ⟨by simp, by simp, h2.1, h2.2⟩
    · exact ⟨by simp, by simp, h3.1, h3.2⟩
    · have d5 : (⟨5, by omega⟩ : Fin q) = cA ∨
          (⟨5, by omega⟩ : Fin q) = cR := by
        by_contra h
        simp only [not_or] at h
        exact h1 h
      have d4 : (⟨4, by omega⟩ : Fin q) = cA ∨
          (⟨4, by omega⟩ : Fin q) = cR := by
        by_contra h
        simp only [not_or] at h
        exact h2 h
      have d3 : (⟨3, by omega⟩ : Fin q) = cA ∨
          (⟨3, by omega⟩ : Fin q) = cR := by
        by_contra h
        simp only [not_or] at h
        exact h3 h
      rcases d5 with d5 | d5 <;> rcases d4 with d4 | d4 <;>
        rcases d3 with d3 | d3 <;> subst_vars <;> simp_all
  have hFlag : (pickFlag q hRoom cA cR).val ≠ 0 ∧
      (pickFlag q hRoom cA cR).val ≠ 1 ∧
      pickFlag q hRoom cA cR ≠ pickWindow q hRoom cA cR ∧
      pickFlag q hRoom cA cR ≠ cA ∧ pickFlag q hRoom cA cR ≠ cR := by
    simp only [pickFlag]
    split_ifs with h1 h2 h3
    · exact ⟨by simp, by simp, h1.2.2, h1.1, h1.2.1⟩
    · exact ⟨by simp, by simp, h2.2.2, h2.1, h2.2.1⟩
    · exact ⟨by simp, by simp, h3.2.2, h3.1, h3.2.1⟩
    · have d2 : cA = (⟨2, by omega⟩ : Fin q) ∨
          cR = (⟨2, by omega⟩ : Fin q) ∨
          pickWindow q hRoom cA cR = (⟨2, by omega⟩ : Fin q) := by
        by_contra h
        simp only [not_or] at h
        exact h1 ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
      have d3 : cA = (⟨3, by omega⟩ : Fin q) ∨
          cR = (⟨3, by omega⟩ : Fin q) ∨
          pickWindow q hRoom cA cR = (⟨3, by omega⟩ : Fin q) := by
        by_contra h
        simp only [not_or] at h
        exact h2 ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
      have d4 : cA = (⟨4, by omega⟩ : Fin q) ∨
          cR = (⟨4, by omega⟩ : Fin q) ∨
          pickWindow q hRoom cA cR = (⟨4, by omega⟩ : Fin q) := by
        by_contra h
        simp only [not_or] at h
        exact h3 ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
      rcases d2 with d2 | d2 | d2 <;> rcases d3 with d3 | d3 | d3 <;>
        rcases d4 with d4 | d4 | d4 <;> subst_vars <;> simp_all
  obtain ⟨hWin0, hWin1, hWinA, hWinR⟩ := hWin
  obtain ⟨hFlag0, hFlag1, hFlagW, hFlagA, hFlagR⟩ := hFlag
  set cWin := pickWindow q hRoom cA cR with hWinDef
  set cFlag := pickFlag q hRoom cA cR with hFlagDef
  have hWinVal : cWin.val = 5 ∨ cWin.val = 4 ∨ cWin.val = 3 ∨
      cWin.val = 2 := by
    simp only [hWinDef, pickWindow]
    split_ifs <;> simp
  have hCells : cWin = pickWindow q hRoom cA cR ∧
      cFlag = pickFlag q hRoom cA cR :=
    ⟨hWinDef, hFlagDef⟩
  have hDistinct : cFlag.val ≠ 0 ∧ cFlag.val ≠ 1 ∧ cWin.val ≠ 0 ∧
      cWin.val ≠ 1 ∧ cFlag ≠ cWin ∧ cFlag ≠ cA ∧ cFlag ≠ cR ∧
      cWin ≠ cA ∧ cWin ≠ cR :=
    ⟨hFlag0, hFlag1, hWin0, hWin1, hFlagW, hFlagA, hFlagR, hWinA, hWinR⟩
  set cS := pickScratch q hRoom cA cR cFlag cWin with hScratchEq
  have hScratchDistinct : cS.val ≠ 0 ∧ cS.val ≠ 1 ∧ cS ≠ cFlag ∧
      cS ≠ cWin ∧ cS ≠ cR :=
    pickScratch_distinct q hRoom cA cR cFlag cWin hcA0 hcA1 hDistinct
  classical
  let classify : Instr → Bool := fun i =>
    if Innocuous q w hq hw Instr step MemTrap i then false else true
  have hClassify : ∀ (i : Instr),
      Innocuous q w hq hw Instr step MemTrap i → classify i = false :=
    fun i hi => ite_eq_left hi
  have hClassifySens : ∀ (i : Instr),
      ¬Innocuous q w hq hw Instr step MemTrap i → classify i = true :=
    fun i hi => ite_eq_right hi
  obtain ⟨dA, hDA⟩ := hTable [cFlag, cWin]
    (fun _ : List (Fin w) => encodeReloc entryPSW.rel) cA
  obtain ⟨dWin, hDWin⟩ := hTable [cFlag, cWin]
    (fun words : List (Fin w) => (emuTrap q w hq encodePSW decodePSW
      (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩) cWin
  obtain ⟨dR, hDR⟩ := hTable [cFlag, cWin]
    (fun words : List (Fin w) =>
      let g := emuTrap q w hq encodePSW decodePSW
        (rebuildGuest q w hw hq decodePSW words)
      encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩) cR
  obtain ⟨dFlag, hDFlag⟩ := hTable [cFlag, cWin]
    (fun words : List (Fin w) => encodePSW (emuTrap q w hq encodePSW
      decodePSW (rebuildGuest q w hw hq decodePSW words)).psw) cFlag
  obtain ⟨wA, hWA⟩ := Classical.skolem.mp (fun _ : Instr =>
    hTable [cFlag, cWin] (fun _ : List (Fin w) => encodeReloc entryPSW.rel)
      cA)
  obtain ⟨sWin, hSWin⟩ := Classical.skolem.mp (fun _ : Instr =>
    hTable [cFlag, cWin] (fun words : List (Fin w) =>
      readWindowWord w hw words) cS)
  obtain ⟨wWin, hWWin⟩ := Classical.skolem.mp (fun i : Instr =>
    hTable [cFlag, cS] (fun words : List (Fin w) => (step i
      (rebuildGuest q w hw hq decodePSW words)).store ⟨0, by omega⟩) cWin)
  obtain ⟨wR, hWR⟩ := Classical.skolem.mp (fun i : Instr =>
    hTable [cFlag, cS] (fun words : List (Fin w) =>
      let g := step i (rebuildGuest q w hw hq decodePSW words)
      encodePSW ⟨.user, g.psw.pc, ⟨cWin, g.psw.rel.bound⟩⟩) cR)
  obtain ⟨wFlag, hWFlag⟩ := Classical.skolem.mp (fun i : Instr =>
    hTable [cFlag, cS] (fun words : List (Fin w) => encodePSW (step i
      (rebuildGuest q w hw hq decodePSW words)).psw) cFlag)
  let copyBefore : Instr → List Instr := fun i =>
    if cA = cR then sWin i ++ wWin i ++ wA i
    else sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i
  let copyAfter : Instr → List Instr := fun i =>
    if cA = cR then wR i ++ wFlag i else []
  let copyDispBefore : List Instr := dA ++ dWin
  let copyDispAfter : List Instr := dR ++ dFlag
  have hCompD : copyDispBefore = dA ++ dWin ∧
      copyDispAfter = dR ++ dFlag :=
    ⟨rfl, rfl⟩
  have hCompR : (cA = cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wA i ∧
        copyAfter i = wR i ++ wFlag i) ∧
      (cA ≠ cR → ∀ (i : Instr),
        copyBefore i = sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i ∧
        copyAfter i = []) := by
    constructor
    · intro hEq i
      show (if cA = cR then sWin i ++ wWin i ++ wA i
        else sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i) =
        sWin i ++ wWin i ++ wA i ∧
        (if cA = cR then wR i ++ wFlag i else []) = wR i ++ wFlag i
      rw [ite_eq_left hEq, ite_eq_left hEq]
      exact ⟨rfl, rfl⟩
    · intro hNe i
      show (if cA = cR then sWin i ++ wWin i ++ wA i
        else sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i) =
        sWin i ++ wWin i ++ wR i ++ wFlag i ++ wA i ∧
        (if cA = cR then wR i ++ wFlag i else []) = []
      rw [ite_eq_right hNe, ite_eq_right hNe]
      exact ⟨rfl, rfl⟩
  obtain ⟨hEff, hInj, hCommDirect⟩ :=
    gapDirect q w hq hw hRoom Instr step MemTrap encodePSW decodePSW
      entryPSW cA cR cFlag cWin hCells hDistinct classify hClassify
      copyBefore copyAfter copyDispBefore copyDispAfter allocator retSeq
      hCodec hTrap hLocal
  obtain ⟨hTrapMem, hTrapComm, hDispEntry⟩ :=
    gapTrap q w hq hw hRoom Instr step MemTrap encodePSW decodePSW
      entryPSW cA cR cFlag cWin hCells hDistinct allocator encodeReloc
      ⟨hAllocNe, hcA0, hcA1, hAllocPre, hAllocBody⟩ retSeq
      ⟨hRetNe, hcR0, hcR1, hRetPre, hRetBody⟩ hEntryMode hEntryRel
      hEntryBound hEntryLand dA dWin dR dFlag copyDispBefore copyDispAfter
      hCompD hDA hDWin hDR hDFlag classify copyBefore copyAfter hCodec
      hTrap hLocal
  obtain ⟨hCommSens, hResCtrl, hSupExec⟩ :=
    gapSensitive q w hq hw hRoom Instr step MemTrap encodePSW decodePSW entryPSW cA cR cFlag cWin
      hCells hDistinct allocator encodeReloc ⟨hAllocNe, hcA0, hcA1, hAllocPre, hAllocBody⟩ retSeq
      ⟨hRetNe, hcR0, hcR1, hRetPre, hRetBody⟩ hEntryMode hEntryRel hEntryBound hEntryLand cS
      hScratchEq hScratchDistinct sWin wWin wR wFlag wA copyBefore copyAfter hCompR hSWin hWWin hWR
      hWFlag hWA classify hClassifySens dA dWin dR dFlag copyDispBefore copyDispAfter hCompD hDA
      hDWin hDR hDFlag hCodec hTrap hLocal hSensSubsetPriv
  have h1F : (⟨1, by omega⟩ : Fin q) ≠ cFlag :=
    Fin.ne_of_val_ne (Ne.symm hFlag1)
  have h1W : (⟨1, by omega⟩ : Fin q) ≠ cWin :=
    Fin.ne_of_val_ne (Ne.symm hWin1)
  have hEquiv : WindowEquivalence q w hq Instr step MemTrap encodePSW entryPSW
      (mkControl Instr classify copyBefore copyAfter copyDispBefore
        copyDispAfter allocator retSeq) := by
    refine ⟨⟨cWin.val, 1, ?_, ?_, ?_, hw,
      mkToHost q w hw hq entryPSW encodePSW cFlag cWin, ?_,
      (mkControl Instr classify copyBefore copyAfter copyDispBefore
        copyDispAfter allocator retSeq).routine, ?_, ?_⟩,
      fun i => rfl, fun t => rfl, ?_⟩
    · rcases hWinVal with h | h | h | h <;> omega
    · decide
    · rcases hWinVal with h | h | h | h <;> omega
    · exact hInj
    · intro i s h h' hnotrap
      by_cases hi : Innocuous q w hq hw Instr step MemTrap i
      · have hc := hClassify i hi
        simp only [mkControl, mkRoutine, hc]
        exact hCommDirect i hi s h h' hnotrap
      · exact hCommSens i hi s h h' hnotrap
    · intro i s h h' htrap
      exact ⟨hTrapMem i s h htrap, hTrapComm i s h h' htrap⟩
    · intro t
      show (mkToHost q w hw hq entryPSW encodePSW cFlag cWin t).store
        ⟨1, by omega⟩ = encodePSW entryPSW
      simp only [mkToHost]
      simp [h1F, h1W]
  exact ⟨mkControl Instr classify copyBefore copyAfter copyDispBefore
    copyDispAfter allocator retSeq, entryPSW, hEntryMode, hEff, hResCtrl,
    hEquiv, hSupExec, hDispEntry⟩

end PopekGoldberg

