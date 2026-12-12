/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Machine
public import CSLibExt.Computability.Complexity.LogReg.Bits
public import Mathlib.Basic.Finite.Sum

/-!
# Compiling core programs to multi-tape machines

Every core program `p : Core.Stmt k` is compiled to a multi-tape machine `p.toTM` with `k` work
tapes, one register per tape, and finitely many states. Increments and decrements are the binary
machines of `LogReg.Bits` placed on their tape, input-head moves are one-step machines, and
sequencing, branching and loops are the combinators of `LogReg.Machine`, with the core tests read
off the first cells of the tapes and the input symbol under the head.

## Main definitions

* `Cslib.Complexity.LogReg.Core.Test.read`: a core test as a test of the symbols under the heads.
* `Cslib.Complexity.LogReg.Core.Stmt.State`, `Cslib.Complexity.LogReg.Core.Stmt.toTM`.

## Main results

* `Cslib.Complexity.LogReg.Core.Exec.runs`: a bounded core run is a run of the compiled machine
  whose work-tape heads stay within `[-(Nat.size B + 1), Nat.size B + 1]`.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg.Core

open Turing Turing.MultiTapeTM Function TM

variable {k : ℕ}

/-- **Core tests on head symbols.** The test `t` evaluated on the input symbol `a` and the work
symbols `w` under the heads: `nz i` holds when cell `0` of tape `i` is not blank, `odd i` when it
holds `true`, `inBlank` when `a` is blank, `inTrue` when `a = true`, and `not t` negates `t`. -/
def Test.read : Test k → Option Bool → (Fin k → Option Bool) → Bool
  | .nz i, _, w => (w i).isSome
  | .odd i, _, w => w i == some true
  | .inBlank, a, _ => a.isNone
  | .inTrue, a, _ => a == some true
  | .not t, a, w => !t.read a w

/-- **Reading a test off the tapes.** On a register configuration, the symbols under the heads
evaluate every core test as `Test.eval` does on the head position and the registers. -/
theorem Test.read_eq_eval (t : Test k) (x : List Bool) (h : Fin (x.length + 2))
    (τ : Fin k → ℕ) : t.read (inputAt x h) (fun i => (τ i).bits.head?) = t.eval x h τ := by
  induction t with
  | nz i => by_cases hi : τ i = 0 <;> simp [Test.read, Test.eval, head?_bits, hi]
  | odd i =>
    by_cases hi : τ i = 0 <;> by_cases ho : τ i % 2 = 1 <;>
      simp [Test.read, Test.eval, head?_bits, hi, ho]
  | inBlank => rfl
  | inTrue => rfl
  | not t ih => simp [Test.read, Test.eval, ih]

/-- **Control states of a compiled program**: one state for input-head moves and the empty
statement, the states of the binary increment and decrement machines, the sum of the states of
the parts for a sequence, plus one test state for a branch or a loop. -/
def Stmt.State : Stmt k → Type
  | .skip => Unit
  | .inc _ => IncState
  | .dec _ => DecState
  | .left => Unit
  | .right => Unit
  | .seq s u => s.State ⊕ u.State
  | .ite _ s u => Unit ⊕ (s.State ⊕ u.State)
  | .loop _ body => Unit ⊕ body.State

/-- **The compiled machine** of a core program, with one work tape per register: `inc i` and
`dec i` are the binary increment and decrement machines placed on tape `i`, `left`, `right` and
`skip` move the input head by `-1`, `1` and `0`, and sequences, branches and loops are
`Turing.MultiTapeTM.seq`, `TM.iteTM` and `TM.whileTM` on `Test.read`. -/
noncomputable def Stmt.toTM : (p : Stmt k) → MultiTapeTM k Bool p.State
  | .skip => moveTM 0
  | .inc i => incTM.extendTapes (tapeEmb i)
  | .dec i => decTM.extendTapes (tapeEmb i)
  | .left => moveTM .neg
  | .right => moveTM .pos
  | .seq s u => s.toTM.seq u.toTM
  | .ite t s u => iteTM t.read s.toTM u.toTM
  | .loop t body => whileTM t.read body.toTM

/-- **Compiled machines have finitely many states.** -/
theorem Stmt.finite_State : ∀ p : Stmt k, Finite p.State
  | .skip => inferInstanceAs (Finite Unit)
  | .inc _ => inferInstanceAs (Finite IncState)
  | .dec _ => inferInstanceAs (Finite DecState)
  | .left => inferInstanceAs (Finite Unit)
  | .right => inferInstanceAs (Finite Unit)
  | .seq s u => have := s.finite_State; have := u.finite_State; inferInstanceAs (Finite (_ ⊕ _))
  | .ite _ s u =>
    have := s.finite_State; have := u.finite_State; inferInstanceAs (Finite (Unit ⊕ (_ ⊕ _)))
  | .loop _ body => have := body.finite_State; inferInstanceAs (Finite (Unit ⊕ _))

/-- **Correctness of the compiled machine.** If on input `x` the core program `p` runs with bound
`B` from head position `h` and registers `τ` to `h'` and `τ'`, then the compiled machine, started
in its initial state on the binary words of `τ` with the input head at `h`, halts on the binary
words of `τ'` with the input head at `h'`, every work-tape head staying within
`[-(Nat.size B + 1), Nat.size B + 1]`. -/
theorem Exec.runs {x : List Bool} {B : ℕ} {p : Stmt k} {h h' : Fin (x.length + 2)}
    {τ τ' : Fin k → ℕ} (e : Exec x B p h τ h' τ') :
    Runs p.toTM x h τ h' τ' (Nat.size B + 1) := by
  induction e with
  | @skip h τ =>
    have r := runs_moveTM (k := k) 0 h τ (Nat.size B + 1)
    rw [moveInputPos_zero] at r
    exact r
  | @inc i h τ hB =>
    obtain ⟨q, hq₁, hq₂, hqw⟩ := exists_runPath_incTM (input := x) h [] (τ i)
    exact runs_extendTapes i rfl ⟨q, hq₁, hq₂, fun c hc => mem_window_mono (hqw c hc)
      (by have := Nat.size_le_size (show τ i + 1 ≤ B by omega); omega)⟩
  | @dec i h τ hB =>
    obtain ⟨q, hq₁, hq₂, hqw⟩ := exists_runPath_decTM (input := x) h [] (τ i)
    exact runs_extendTapes i rfl ⟨q, hq₁, hq₂, fun c hc => mem_window_mono (hqw c hc)
      (by have := Nat.size_le_size hB.le; omega)⟩
  | left => exact runs_moveTM _ _ _ _
  | right => exact runs_moveTM _ _ _ _
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | iteTrue ht _ ih => exact Runs.ite_true (by rw [Test.read_eq_eval]; exact ht) ih
  | iteFalse ht _ ih => exact Runs.ite_false (by rw [Test.read_eq_eval]; exact ht) ih
  | loopFalse ht => exact Runs.while_false (by rw [Test.read_eq_eval]; exact ht)
  | loopTrue ht _ _ ih₁ ih₂ =>
    exact Runs.while_true (by rw [Test.read_eq_eval]; exact ht) ih₁ ih₂

end Cslib.Complexity.LogReg.Core
