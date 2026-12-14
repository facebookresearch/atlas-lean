/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.ControlFlowIntegrity.MachineCodeUnderAttack

/-! # Machine code under a memory-corrupting attacker: consumer shapes and examples -/

@[expose] public section

open Cslib.ControlFlowIntegrity

section Laws

variable (n : ℕ+) (decode : ℕ → Instruction)

-- The four laws, in the stated form.
example (s : State n) : (machineCodeUnderAttack n decode).1.initial s ↔ s.pc = 0 :=
  (machineCodeUnderAttack n decode).2.1 s

example (s t : State n) :
    (machineCodeUnderAttack n decode).1.normal s t ↔ normalStep decode s t :=
  (machineCodeUnderAttack n decode).2.2.1 s t

example (s t : State n) :
    (machineCodeUnderAttack n decode).1.attack s t ↔ attackStep s t :=
  (machineCodeUnderAttack n decode).2.2.2.1 s t

example (s t : State n) :
    (machineCodeUnderAttack n decode).1.next s t ↔
      (machineCodeUnderAttack n decode).1.normal s t ∨
        (machineCodeUnderAttack n decode).1.attack s t :=
  (machineCodeUnderAttack n decode).2.2.2.2 s t

end Laws

section Examples

-- A one-instruction program whose code word decodes to `jd 0`, at its entry, with every word zero.
def loopState : State 1 where
  code := fun _ => 0
  data := fun _ => 0
  registers := fun _ => 0
  pc := 0

-- The state is an entry state.
example : (machineCodeUnderAttack 1 fun _ => .jd 0).1.initial loopState :=
  ((machineCodeUnderAttack 1 fun _ => .jd 0).2.1 loopState).2 rfl

-- The jump to address zero steps normally back to the same state.
example : (machineCodeUnderAttack 1 fun _ => .jd 0).1.next loopState loopState :=
  ((machineCodeUnderAttack 1 _).2.2.2.2 _ _).2
    (Or.inl (((machineCodeUnderAttack 1 _).2.2.1 _ _).2 ⟨by decide, rfl, by decide⟩))

-- A program whose code decodes to `illegal` has no normal step.
example (s t : State 1) : ¬ (machineCodeUnderAttack 1 fun _ => .illegal).1.normal s t := by
  rw [(machineCodeUnderAttack 1 _).2.2.1]
  rintro ⟨_, h, _⟩
  simp [execute] at h

-- An attacker may overwrite register three.
example : (machineCodeUnderAttack 1 fun _ => .jd 0).1.attack loopState
    { loopState with registers := Function.update loopState.registers 3 7 } := by
  rw [(machineCodeUnderAttack 1 _).2.2.2.1]
  refine ⟨rfl, rfl, fun r hr => Function.update_of_ne ?_ _ _⟩
  rintro rfl
  exact absurd hr (by decide)

-- An attacker may not move the program counter.
example : ¬ (machineCodeUnderAttack 1 fun _ => .jd 0).1.attack loopState
    { loopState with pc := 1 } := by
  rw [(machineCodeUnderAttack 1 _).2.2.2.1]
  rintro ⟨-, h, -⟩
  simp [loopState] at h

end Examples

#print axioms machineCodeUnderAttack

end
