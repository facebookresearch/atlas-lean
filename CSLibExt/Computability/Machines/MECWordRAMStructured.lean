/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MECWordRAM

/-!
# Structured programs for the MEC word RAM

A small structured language (single instructions, sequencing, `if` and `while` on a register) with
a big-step semantics that counts machine steps, and its compilation to the instruction list of
`Cslib.Computability.Machines.MECWordRAM`. `exec_compile` shows that the compiled code, placed at
any offset of a program, runs a terminating execution in exactly the counted number of steps;
`run_compile_halt` reads off the halted configuration of a whole program.
-/

@[expose] public section

namespace Cslib.Computability.Machines.MECWordRAM.Structured

open Cslib.Computability.Machines.MECWordRAM

-- Registers and memory of the machine.
structure State where
  regs : ℕ → ℕ
  mem : ℕ → ℕ

inductive Stmt
  | lit (dst value : ℕ)
  | arith (dst : ℕ) (op : Arithmetic) (a b : ℕ)
  | load (dst address : ℕ)
  | store (address src : ℕ)
  | input (dst : ℕ) (field : InputField) (j k : ℕ)
  | skip
  | seq (p q : Stmt)
  | ite (c : ℕ) (p q : Stmt)
  | loop (c : ℕ) (body : Stmt)

namespace Stmt

def size : Stmt → ℕ
  | .seq p q => p.size + q.size
  | .ite _ p q => p.size + q.size + 2
  | .loop _ b => b.size + 2
  | .skip => 0
  | _ => 1

def compile : Stmt → ℕ → List Instruction
  | .lit d v, _ => [.literal d v]
  | .arith d op a b, _ => [.arithmetic d op a b]
  | .load d a, _ => [.load d a]
  | .store a s, _ => [.store a s]
  | .input d f j k, _ => [.input d f j k]
  | .skip, _ => []
  | .seq p q, pc => p.compile pc ++ q.compile (pc + p.size)
  | .ite c p q, pc =>
      [.branch c (pc + p.size + 2) (pc + 1)] ++ p.compile (pc + 1) ++
        [.branch c (pc + p.size + q.size + 2) (pc + p.size + q.size + 2)] ++
          q.compile (pc + p.size + 2)
  | .loop c b, pc => [.branch c (pc + b.size + 2) (pc + 1)] ++ b.compile (pc + 1) ++
      [.branch c pc pc]

theorem length_compile : ∀ (p : Stmt) (pc : ℕ), (p.compile pc).length = p.size
  | .lit .., _ | .arith .., _ | .load .., _ | .store .., _ | .input .., _ | .skip, _ => rfl
  | .seq p q, pc => by simp [compile, size, length_compile p, length_compile q]
  | .ite c p q, pc => by simp [compile, size, length_compile p, length_compile q]; omega
  | .loop c b, pc => by simp [compile, size, length_compile b]

end Stmt

open Stmt

variable (W : ℕ) (readInput : InputField → ℕ → ℕ → ℕ)

-- Big-step semantics with the number of machine steps; every written value is reduced modulo
-- `W`.
inductive Exec : Stmt → State → State → ℕ → Prop
  | lit (d v : ℕ) (s : State) : Exec (.lit d v) s ⟨writeWord s.regs d (v % W), s.mem⟩ 1
  | arith (d : ℕ) (op : Arithmetic) (a b : ℕ) (s : State) :
      Exec (.arith d op a b) s
        ⟨writeWord s.regs d (op.eval (s.regs a) (s.regs b) % W), s.mem⟩ 1
  | load (d a : ℕ) (s : State) :
      Exec (.load d a) s ⟨writeWord s.regs d (s.mem (s.regs a) % W), s.mem⟩ 1
  | store (a src : ℕ) (s : State) :
      Exec (.store a src) s ⟨s.regs, writeWord s.mem (s.regs a) (s.regs src % W)⟩ 1
  | input (d : ℕ) (f : InputField) (j k : ℕ) (s : State) :
      Exec (.input d f j k) s
        ⟨writeWord s.regs d (readInput f (s.regs j) (s.regs k) % W), s.mem⟩ 1
  | skip (s : State) : Exec .skip s s 0
  | seq {p q : Stmt} {s s₁ s₂ : State} {a b : ℕ} :
      Exec p s s₁ a → Exec q s₁ s₂ b → Exec (.seq p q) s s₂ (a + b)
  | iteTrue {c : ℕ} {p q : Stmt} {s s' : State} {a : ℕ} :
      s.regs c ≠ 0 → Exec p s s' a → Exec (.ite c p q) s s' (a + 2)
  | iteFalse {c : ℕ} {p q : Stmt} {s s' : State} {a : ℕ} :
      s.regs c = 0 → Exec q s s' a → Exec (.ite c p q) s s' (a + 1)
  | loopDone {c : ℕ} {b : Stmt} {s : State} : s.regs c = 0 → Exec (.loop c b) s s 1
  | loopStep {c : ℕ} {b : Stmt} {s s₁ s₂ : State} {a k : ℕ} :
      s.regs c ≠ 0 → Exec b s s₁ a → Exec (.loop c b) s₁ s₂ k →
        Exec (.loop c b) s s₂ (a + 2 + k)

-- The program `prog` holds the instruction list `l` from position `pc` on.
def Holds (prog : List Instruction) (pc : ℕ) (l : List Instruction) : Prop :=
  ∀ i < l.length, prog[pc + i]? = l[i]?

theorem Holds.append_left {prog : List Instruction} {pc : ℕ} {l₁ l₂ : List Instruction}
    (h : Holds prog pc (l₁ ++ l₂)) : Holds prog pc l₁ := fun i hi => by
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem Holds.append_right {prog : List Instruction} {pc : ℕ} {l₁ l₂ : List Instruction}
    (h : Holds prog pc (l₁ ++ l₂)) : Holds prog (pc + l₁.length) l₂ := fun i hi => by
  rw [Nat.add_assoc, h (l₁.length + i) (by simp; omega),
    List.getElem?_append_right (by omega)]
  simp

theorem Holds.head {prog : List Instruction} {pc : ℕ} {x : Instruction} {l : List Instruction}
    (h : Holds prog pc (x :: l)) : prog[pc]? = some x := by
  simpa using h 0 (by simp)

theorem Holds.tail {prog : List Instruction} {pc : ℕ} {x : Instruction} {l : List Instruction}
    (h : Holds prog pc (x :: l)) : Holds prog (pc + 1) l := fun i hi => by
  have := h (i + 1) (by simp; omega)
  rw [show pc + (i + 1) = pc + 1 + i by omega] at this
  simpa using this

-- The configuration at program counter `pc` with state `s`, not halted.
def cfg (pc : ℕ) (s : State) : Configuration := ⟨pc, s.regs, s.mem, false⟩

theorem cfg_congr {a b : ℕ} {s : State} (h : a = b) : cfg a s = cfg b s := by rw [h]

section steps

variable {prog : List Instruction} {pc : ℕ} {s : State}

theorem step_cfg_literal {d v : ℕ} (h : prog[pc]? = some (.literal d v)) :
    step W prog readInput (cfg pc s) = cfg (pc + 1) ⟨writeWord s.regs d (v % W), s.mem⟩ := by
  simp [step, cfg, h]

theorem step_cfg_arith {d : ℕ} {op : Arithmetic} {a b : ℕ}
    (h : prog[pc]? = some (.arithmetic d op a b)) :
    step W prog readInput (cfg pc s) =
      cfg (pc + 1) ⟨writeWord s.regs d (op.eval (s.regs a) (s.regs b) % W), s.mem⟩ := by
  simp [step, cfg, h]

theorem step_cfg_load {d a : ℕ} (h : prog[pc]? = some (.load d a)) :
    step W prog readInput (cfg pc s) =
      cfg (pc + 1) ⟨writeWord s.regs d (s.mem (s.regs a) % W), s.mem⟩ := by
  simp [step, cfg, h]

theorem step_cfg_store {a src : ℕ} (h : prog[pc]? = some (.store a src)) :
    step W prog readInput (cfg pc s) =
      cfg (pc + 1) ⟨s.regs, writeWord s.mem (s.regs a) (s.regs src % W)⟩ := by
  simp [step, cfg, h]

theorem step_cfg_input {d : ℕ} {f : InputField} {j k : ℕ}
    (h : prog[pc]? = some (.input d f j k)) :
    step W prog readInput (cfg pc s) =
      cfg (pc + 1) ⟨writeWord s.regs d (readInput f (s.regs j) (s.regs k) % W), s.mem⟩ := by
  simp [step, cfg, h]

theorem step_cfg_branch {c z nz : ℕ} (h : prog[pc]? = some (.branch c z nz)) :
    step W prog readInput (cfg pc s) = cfg (if s.regs c = 0 then z else nz) s := by
  by_cases hc : s.regs c = 0 <;> simp [step, cfg, h, hc]

end steps

-- **Compiled code runs as its big-step semantics.** If `p` executes from `s` to `s'` in `k`
-- steps and the program holds the compilation of `p` at `pc`, then `k` machine steps lead from
-- `pc` with state `s` to `pc + p.size` with state `s'`.
theorem exec_compile {prog : List Instruction} {p : Stmt} {s s' : State} {k : ℕ}
    (h : Exec W readInput p s s' k) :
    ∀ pc, Holds prog pc (p.compile pc) →
      (step W prog readInput)^[k] (cfg pc s) = cfg (pc + p.size) s' := by
  induction h with
  | lit d v s =>
    intro pc hp
    rw [Function.iterate_one, step_cfg_literal W readInput hp.head]
    rfl
  | arith d op a b s =>
    intro pc hp
    rw [Function.iterate_one, step_cfg_arith W readInput hp.head]
    rfl
  | load d a s =>
    intro pc hp
    rw [Function.iterate_one, step_cfg_load W readInput hp.head]
    rfl
  | store a src s =>
    intro pc hp
    rw [Function.iterate_one, step_cfg_store W readInput hp.head]
    rfl
  | input d f j k s =>
    intro pc hp
    rw [Function.iterate_one, step_cfg_input W readInput hp.head]
    rfl
  | skip s =>
    intro pc _
    rfl
  | @seq p q s s₁ s₂ a b _ _ ih₁ ih₂ =>
    intro pc hp
    have hp₁ := hp.append_left
    have hp₂ := hp.append_right
    rw [length_compile] at hp₂
    rw [Nat.add_comm a b, Function.iterate_add_apply, ih₁ pc hp₁, ih₂ _ hp₂]
    exact cfg_congr (by simp only [Stmt.size]; omega)
  | @iteTrue c p q s s' a hc _ ih =>
    intro pc hp
    simp only [Stmt.compile, List.append_assoc, List.cons_append, List.nil_append] at hp
    have h0 := hp.head
    have hrest := hp.tail
    have hp₁ := hrest.append_left
    have hj := hrest.append_right.head
    rw [length_compile] at hj
    rw [show a + 2 = 1 + (a + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply (n := a), step_cfg_branch W readInput h0, ite_eq_right hc,
      ih (pc + 1) hp₁, Function.iterate_one, step_cfg_branch W readInput hj, ite_self]
    exact cfg_congr (by simp only [Stmt.size]; omega)
  | @iteFalse c p q s s' a hc _ ih =>
    intro pc hp
    simp only [Stmt.compile, List.append_assoc, List.cons_append, List.nil_append] at hp
    have h0 := hp.head
    have hq := hp.tail.append_right.tail
    rw [length_compile, show pc + 1 + p.size + 1 = pc + p.size + 2 by omega] at hq
    rw [Function.iterate_succ_apply, step_cfg_branch W readInput h0, ite_eq_left hc, ih _ hq]
    exact cfg_congr (by simp only [Stmt.size]; omega)
  | @loopDone c b s hc =>
    intro pc hp
    simp only [Stmt.compile, List.cons_append, List.nil_append] at hp
    rw [Function.iterate_one, step_cfg_branch W readInput hp.head, ite_eq_left hc]
    exact cfg_congr (by simp only [Stmt.size]; omega)
  | @loopStep c b s s₁ s₂ a k hc _ _ ihb ihl =>
    intro pc hp
    have hp' := hp
    simp only [Stmt.compile, List.cons_append, List.nil_append] at hp'
    have h0 := hp'.head
    have hrest := hp'.tail
    have hb := hrest.append_left
    have hj := hrest.append_right.head
    rw [length_compile] at hj
    rw [show a + 2 + k = k + (1 + (a + 1)) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_succ_apply (n := a),
      step_cfg_branch W readInput h0, ite_eq_right hc, ihb (pc + 1) hb, Function.iterate_one,
      step_cfg_branch W readInput hj, ite_self, ihl pc hp]

-- **Running a compiled program to its halt.** For the program `p.compile 0 ++ [.halt]`, if `p`
-- executes from the all-zero state to `s'` in `k` steps, then after `k + 1` steps of `run` the
-- machine has halted with the registers and memory of `s'`.
theorem run_compile_halt {p : Stmt} {s' : State} {k : ℕ}
    (h : Exec W readInput p ⟨fun _ => 0, fun _ => 0⟩ s' k) :
    run W (p.compile 0 ++ [.halt]) readInput (k + 1) =
      ⟨p.size, s'.regs, s'.mem, true⟩ := by
  have hp : Holds (p.compile 0 ++ [.halt]) 0 (p.compile 0) := fun i hi => by
    rw [Nat.zero_add]
    exact List.getElem?_append_left hi
  have hk := exec_compile W readInput h 0 hp
  have hinit : initial = cfg 0 ⟨fun _ => 0, fun _ => 0⟩ := rfl
  rw [run, Function.iterate_succ_apply', hinit, hk, Nat.zero_add]
  have hh : (p.compile 0 ++ [Instruction.halt])[p.size]? = some .halt := by
    rw [List.getElem?_append_right (by simp [length_compile])]
    simp [length_compile]
  simp [step, cfg, hh]

/-! ### Reasoning about executions -/

namespace Stmt

-- A statement without loops.
def LoopFree : Stmt → Prop
  | .seq p q => p.LoopFree ∧ q.LoopFree
  | .ite _ p q => p.LoopFree ∧ q.LoopFree
  | .loop .. => False
  | _ => True

instance decLoopFree : (p : Stmt) → Decidable p.LoopFree
  | .seq p q =>
    haveI := decLoopFree p
    haveI := decLoopFree q
    inferInstanceAs (Decidable (p.LoopFree ∧ q.LoopFree))
  | .ite _ p q =>
    haveI := decLoopFree p
    haveI := decLoopFree q
    inferInstanceAs (Decidable (p.LoopFree ∧ q.LoopFree))
  | .loop .. => isFalse id
  | .lit .. => isTrue trivial
  | .arith .. => isTrue trivial
  | .load .. => isTrue trivial
  | .store .. => isTrue trivial
  | .input .. => isTrue trivial
  | .skip => isTrue trivial

-- The final state of a statement without loops.
def eval : Stmt → State → State
  | .lit d v, s => ⟨writeWord s.regs d (v % W), s.mem⟩
  | .arith d op a b, s => ⟨writeWord s.regs d (op.eval (s.regs a) (s.regs b) % W), s.mem⟩
  | .load d a, s => ⟨writeWord s.regs d (s.mem (s.regs a) % W), s.mem⟩
  | .store a src, s => ⟨s.regs, writeWord s.mem (s.regs a) (s.regs src % W)⟩
  | .input d f j k, s => ⟨writeWord s.regs d (readInput f (s.regs j) (s.regs k) % W), s.mem⟩
  | .skip, s => s
  | .seq p q, s => q.eval (p.eval s)
  | .ite c p q, s => if s.regs c = 0 then q.eval s else p.eval s
  | .loop .., s => s

-- The number of steps of a statement without loops.
def steps : Stmt → State → ℕ
  | .seq p q, s => p.steps s + q.steps (p.eval W readInput s)
  | .ite c p q, s => if s.regs c = 0 then q.steps s + 1 else p.steps s + 2
  | .skip, _ => 0
  | .loop .., _ => 0
  | _, _ => 1

end Stmt

theorem exec_eval : ∀ (p : Stmt), p.LoopFree → ∀ s : State,
    Exec W readInput p s (p.eval W readInput s) (p.steps W readInput s)
  | .lit d v, _, s => Exec.lit d v s
  | .arith d op a b, _, s => Exec.arith d op a b s
  | .load d a, _, s => Exec.load d a s
  | .store a src, _, s => Exec.store a src s
  | .input d f j k, _, s => Exec.input d f j k s
  | .skip, _, s => Exec.skip s
  | .seq p q, h, s => Exec.seq (exec_eval p h.1 s) (exec_eval q h.2 _)
  | .loop _ _, h, _ => absurd h (by simp [Stmt.LoopFree])
  | .ite c p q, h, s => by
    by_cases hc : s.regs c = 0
    · have e1 : Stmt.eval W readInput (.ite c p q) s = q.eval W readInput s := by
        simp [Stmt.eval, hc]
      have e2 : Stmt.steps W readInput (.ite c p q) s = q.steps W readInput s + 1 := by
        simp [Stmt.steps, hc]
      rw [e1, e2]
      exact Exec.iteFalse hc (exec_eval q h.2 s)
    · have e1 : Stmt.eval W readInput (.ite c p q) s = p.eval W readInput s := by
        simp [Stmt.eval, hc]
      have e2 : Stmt.steps W readInput (.ite c p q) s = p.steps W readInput s + 2 := by
        simp [Stmt.steps, hc]
      rw [e1, e2]
      exact Exec.iteTrue hc (exec_eval p h.1 s)

theorem Exec.of_eq {p : Stmt} {s s' s'' : State} {k k' : ℕ} (h : Exec W readInput p s s' k)
    (hs : s' = s'') (hk : k = k') : Exec W readInput p s s'' k' := by
  subst hs hk
  exact h

-- Counting loops: a loop whose body, at iteration `j < N` and with counter register `c`
-- holding `N - j`, establishes the invariant for `j + 1`, sets the counter to `N - (j + 1)`
-- and costs at most `B` steps, runs from a state with counter `N` to a state satisfying the
-- invariant for `N` within `N * (B + 2) + 1` steps.
theorem exec_loop_count {c : ℕ} {b : Stmt} (Inv : ℕ → State → Prop) (N B : ℕ)
    (hbody : ∀ j < N, ∀ s : State, Inv j s → s.regs c = N - j →
      ∃ s' a, Exec W readInput b s s' a ∧ a ≤ B ∧ Inv (j + 1) s' ∧ s'.regs c = N - (j + 1))
    {s : State} (h0 : Inv 0 s) (hc : s.regs c = N) :
    ∃ s' k, Exec W readInput (.loop c b) s s' k ∧ k ≤ N * (B + 2) + 1 ∧ Inv N s' := by
  suffices H : ∀ r j, j + r = N → ∀ s : State, Inv j s → s.regs c = N - j →
      ∃ s' k, Exec W readInput (.loop c b) s s' k ∧ k ≤ r * (B + 2) + 1 ∧ Inv N s' by
    exact H N 0 (by omega) s h0 (by omega)
  intro r
  induction r with
  | zero =>
    intro j hj s hs hcs
    refine ⟨s, 1, Exec.loopDone (by omega), by omega, ?_⟩
    rw [show N = j by omega]
    exact hs
  | succ r ih =>
    intro j hj s hs hcs
    obtain ⟨s₁, a, hb, ha, hs₁, hc₁⟩ := hbody j (by omega) s hs hcs
    obtain ⟨s₂, k, hl, hk, hs₂⟩ := ih (j + 1) (by omega) s₁ hs₁ hc₁
    refine ⟨s₂, a + 2 + k, Exec.loopStep (by omega) hb hl, ?_, hs₂⟩
    rw [Nat.add_mul]
    omega

end Cslib.Computability.Machines.MECWordRAM.Structured
