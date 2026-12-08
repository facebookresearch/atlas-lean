/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.CounterMachines
public import CSLibExt.Computability.Decidability.TM0Halting

/-!
# Binary single-tape simulation by counter machines
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ThreeCounterSimulationWanted

open Decidability Turing MetaMathlibExt.TM2Recursive

def atBoundary {Q : Type*} (pc : Q → Bool → ℕ) (q : Q) (b : Bool) (L R : ℕ)
    (s : CounterState) : Prop :=
  s.pc = pc q b ∧ s.regs 0 = L ∧ s.regs 1 = R ∧ ∀ r, 2 ≤ r → s.regs r = 0

def represents {Q : Type*} (pc : Q → Bool → ℕ) (c : TM0.Cfg Bool Q)
    (s : CounterState) : Prop :=
  ∃ l r : List Bool, c.Tape.left = ListBlank.mk l ∧ c.Tape.right = ListBlank.mk r ∧
    atBoundary pc c.q c.Tape.head (bitsVal l) (bitsVal r) s

def binarySimulation {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (step : CounterState → CounterState) (halted : CounterState → Prop)
    (pc : Q → Bool → ℕ) : Prop :=
  Function.Injective (Function.uncurry pc) ∧
  (∀ q b L R s, atBoundary pc q b L R s → (halted s ↔ M q b = none)) ∧
  (∀ c c' s, TM0.step M c = some c' → represents pc c s →
    ∃ t : ℕ, 0 < t ∧ represents pc c' (step^[t] s) ∧
      ∀ i < t, ¬halted (step^[i] s)) ∧
  (∀ c s, represents pc c s →
    ((StateTransition.eval (TM0.step M) c).Dom ↔ ∃ t : ℕ, halted (step^[t] s))) ∧
  (∀ l : List Bool, TM0HaltsOn M l ↔
    ∃ (s : CounterState) (t : ℕ),
      atBoundary pc default l.headI 0 (bitsVal l.tail) s ∧ halted (step^[t] s)) ∧
  (∀ (q q₁ q' : Q) (b b' : Bool) (L R : ℕ) (d : Dir) (s : CounterState),
    M q b = some (q₁, .write b') → M q₁ b' = some (q', .move d) →
    atBoundary pc q b L R s →
    ∃ t : ℕ, 0 < t ∧
      match d with
      | .left => atBoundary pc q' (decide (L % 2 = 1)) (L / 2)
          (2 * R + cond b' 1 0) (step^[t] s)
      | .right => atBoundary pc q' (decide (R % 2 = 1))
          (2 * L + cond b' 1 0) (R / 2) (step^[t] s))

/-- **Binary tape simulation by three counters, with a four-register realization.**
For every deterministic binary single-tape machine with a finite inhabited state type,
there are uniform three-counter and four-register simulations of every configuration.
The blank bit is false. The left and right half-tapes are encoded least significant bit
first in registers 0 and 1; the state and scanned bit are encoded injectively in finite
control. All other registers are zero at simulation boundaries. Each Turing action takes
a positive finite number of counter steps without premature halting, and halting agrees
on every configuration and input. A write followed by a left or right move has exactly
the binary halving, doubling and parity updates in `binarySimulation`.

Mathlib's TM0 separates writing from moving. The three-counter program carries an
explicit successor label on each instruction. Its total step function is specified by
the register effects of `counterStep`, the zero-test target or explicit successor,
and sticky halting. Separate zero tests and saturating decrements implement conditional
decrement. The four-register program uses `counterStep` itself: only registers 0, 1 and
2 are writable, and register 3 stays zero for control jumps.

Sources: M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics
in theory of Turing machines", Annals of Mathematics 74(3), 437–455 (1961),
https://doi.org/10.2307/1970290; M. L. Minsky, *Computation: Finite and Infinite Machines*,
Prentice-Hall (1967), Chapters 11 and 14. -/
theorem_wanted threeCounterSimulation_wanted (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) :
    ∃ (three : List (CounterInstr × ℕ)) (four : List CounterInstr)
      (step₃ : CounterState → CounterState) (pc₃ pc₄ : Q → Bool → ℕ),
      (∀ instr ∈ three, match instr.1 with
        | .inc r | .dec r | .jz r _ => r < 3) ∧
      (∀ instr ∈ four, match instr with
        | .inc r | .dec r => r < 3
        | .jz r _ => r < 4) ∧
      (∀ s, match three[s.pc]? with
        | none => step₃ s = s
        | some (instr, next) =>
            (step₃ s).regs = (counterStep [instr] { s with pc := 0 }).regs ∧
            (step₃ s).pc = match instr with
              | .jz r target => if s.regs r = 0 then target else next
              | _ => next) ∧
      binarySimulation M step₃ (fun s ↦ three.length ≤ s.pc) pc₃ ∧
      binarySimulation M (counterStep four) (fun s ↦ four.length ≤ s.pc) pc₄

end Cslib.ThreeCounterSimulationWanted
