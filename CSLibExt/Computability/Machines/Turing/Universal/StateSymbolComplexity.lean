/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.Universal.Code
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.List.Basic

/-!
# State-symbol complexity and strong, semi-weak and weak universality

The state-symbol class `TM(m, n)` holds the deterministic single-tape, single-head Turing
machines with `m` control states and `n` tape symbols, one of them blank. A machine of the class
is `Machine m n`: states are `Fin m`, symbols are `Fin n`, and the partial transition function
sends a state and a scanned symbol either to nothing, which halts the machine, or to a new state,
a symbol to write and a direction to move in one step. Inhabiting `Fin m` with the initial state
and `Fin n` with the blank forces `m ≥ 1` and `n ≥ 1`.

A configuration carries the state, the head position and a bi-infinite tape, `Config m n`.
`Machine.step` writes and moves in a single step, `Machine.run` iterates it and
`Machine.HaltsAt` says that a run reaches a configuration with no successor.

`tapeOf b u w v` is the tape `u^ω w v^ω`: the finite word `w` from position `0`, the background
`v` repeated to the right of it and the background `u` repeated to the left, the symbol `b`
standing in where a background is empty.

Universality is stratified by what the backgrounds may be. `SimulatesAll` says that one
encoding, one pair of backgrounds, one halting convention and one way of reading the output
serve every machine and input: the machine halts exactly when the simulated one does, and its
tape then decodes to the simulated output. `IsLocalConvention` is the halting convention the
weaker classes allow, a fixed pattern of the state and a window of fixed radius around the head;
its domain is finite, so it is decidable, and the explicit halting transition is of this form
with radius `0` (`isLocalConvention_step_eq_none`). `DecodesContent` reads the finite content of
a blank-background tape, the same value being required of every window that covers it, and
`DecodesWindow` reads some window, which is all a nowhere-blank tape admits.

The simulated machines are the codes of
`Cslib.Turing.Universal.Code`, whose `evalSteps` is the clocked semantics of the single-tape
machine a code denotes.

- `IsStronglyUniversal`: both backgrounds are blank, so the tape is finitely initialized.
- `IsSemiWeaklyUniversal`: one background is a fixed nonempty word and the other is blank.
- `IsWeaklyUniversal`: both backgrounds are fixed nonempty words.

Two renderings are worth naming. A weak machine's tape is nowhere blank, so it carries no finite
content of its own and its output is read from some window, which leaves a decoding map free to
read the length of the window it is given; the strong class, whose tape is blank off a finite
part, does not allow this, since `DecodesContent` requires the same value of every window that
covers the content. And the halting convention of the weaker classes is local rather than
arbitrary: an arbitrary predicate on configurations could carry the halting problem itself, and
then a machine with no transitions at all would satisfy the weaker notions.

## References

* C. E. Shannon, "A universal Turing machine with two internal states", in *Automata Studies*,
  Annals of Mathematics Studies 34, Princeton University Press, 1956, pp. 157–165, Section 1:
  <https://doi.org/10.1515/9781400882618-007>
* Y. Rogozhin, "Small universal Turing machines", *Theoretical Computer Science* 168(2):215–240,
  1996, Section 1: <https://doi.org/10.1016/S0304-3975(96)00077-1>
* D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
  *Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1:
  <https://doi.org/10.1016/j.tcs.2008.09.051>
-/

@[expose] public section

namespace Cslib.Turing.Universal.StateSymbol

open Cslib.Turing.Universal

/-- **A machine of the state-symbol class `TM(m, n)`.** A deterministic single-tape, single-head
Turing machine with `m` internal states, `n` tape symbols, a distinguished blank symbol and a
partial transition function: at a state and a scanned symbol it either halts, or enters a state,
writes a symbol and moves one cell left or right. Since the initial state inhabits `Fin m` and
the blank inhabits `Fin n`, a machine of this class exists only for `m ≥ 1` and `n ≥ 1`.

Source: Y. Rogozhin, "Small universal Turing machines", *Theoretical Computer Science*
168(2):215–240, 1996, Section 1, and D. Woods and T. Neary, "The complexity of small universal
Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, Section 1. -/
structure Machine (m n : ℕ) where
  /-- The blank symbol. -/
  blank : Fin n
  /-- The initial state. -/
  start : Fin m
  /-- The transition function; `none` halts the machine. -/
  trans : Fin m → Fin n → Option (Fin m × Fin n × Turing.Dir)

/-- **A configuration of a machine of `TM(m, n)`.** The current state, the head position on the
bi-infinite tape, indexed by the integers, and the symbol in each cell. -/
structure Config (m n : ℕ) where
  /-- The current state. -/
  state : Fin m
  /-- The position of the head. -/
  head : ℤ
  /-- The symbol in each cell. -/
  tape : ℤ → Fin n

namespace Machine

variable {m n : ℕ}

/-- **One step.** At the scanned symbol the machine either halts, which is `none`, or enters the
new state, writes the new symbol in the scanned cell and moves one cell in the given
direction. -/
def step (U : Machine m n) (C : Config m n) : Option (Config m n) :=
  (U.trans C.state (C.tape C.head)).map fun qad =>
    { state := qad.1
      head := C.head + (match qad.2.2 with | Turing.Dir.left => -1 | Turing.Dir.right => 1)
      tape := Function.update C.tape C.head qad.2.1 }

/-- **The configuration after `k` steps**, or `none` once the machine has halted. -/
def run (U : Machine m n) (C : Config m n) : ℕ → Option (Config m n)
  | 0 => some C
  | k + 1 => (U.run C k).bind U.step

/-- **A halting run.** Started at `C`, the machine reaches `D` in some number of steps and has no
successor there, which is the explicit halting transition of the strong convention. -/
def HaltsAt (U : Machine m n) (C D : Config m n) : Prop :=
  (∃ k, U.run C k = some D) ∧ U.step D = none

/-- **The machine halts** when started at `C`. -/
def Halts (U : Machine m n) (C : Config m n) : Prop := ∃ D, U.HaltsAt C D

/-- **The window of the tape at and to the right of the head**, of length `ℓ`. -/
def readRight (D : Config m n) (ℓ : ℕ) : List (Fin n) :=
  (List.range ℓ).map fun i => D.tape (D.head + i)

end Machine

/-- **The tape `u^ω w v^ω`.** The finite word `w` occupies the cells `0, …, |w| - 1`, the
background `v` repeats to the right of it and the background `u` repeats to the left of cell `0`,
its last letter in cell `-1`. The symbol `b` stands in wherever a background is empty, so that
`tapeOf b [] w []` is the finitely initialized tape `b^ω w b^ω`. -/
def tapeOf {n : ℕ} (b : Fin n) (u w v : List (Fin n)) : ℤ → Fin n := fun i =>
  if i < 0 then u.getD (u.length - 1 - ((-i - 1).toNat % u.length)) b
  else if i < w.length then w.getD i.toNat b
  else v.getD ((i - w.length).toNat % v.length) b

/-- **The initial configuration** of `U` on the tape `u^ω w v^ω`, with the head on the first
letter of `w` and the machine in its initial state. -/
def initialConfig {m n : ℕ} (U : Machine m n) (u w v : List (Fin n)) : Config m n :=
  { state := U.start, head := 0, tape := tapeOf U.blank u w v }

/-- **A local halting convention.** The convention looks only at the state and at a window of
fixed radius `r` around the head: it holds exactly at the pairs of a state and a window that
belong to a fixed set `P`. Its domain is finite, so every such `P` is decidable, which is what
the sources mean by signalling termination through a fixed computable tape pattern. The explicit
halting transition is of this form, with radius `0`. -/
def IsLocalConvention {m n : ℕ} (stop : Config m n → Prop) : Prop :=
  ∃ (r : ℕ) (P : Set (Fin m × (Fin (2 * r + 1) → Fin n))),
    ∀ D : Config m n,
      stop D ↔ (D.state, fun i : Fin (2 * r + 1) => D.tape (D.head + (i : ℕ) - (r : ℤ))) ∈ P

/-- **Decoding the finite content of a halting tape.** The tape at and to the right of the head
is blank from some cell onwards, and every window that reaches that far decodes to `out`. The
decoded value is then the content of the tape, not a choice of window: a decoding map cannot read
the length of the window it is given as a bound, since the same value is required of every window
that covers the content. -/
def DecodesContent {m n : ℕ} (b : Fin n) (d : List (Fin n) → List ℕ) (D : Config m n)
    (out : List ℕ) : Prop :=
  (∃ ℓ : ℕ, ∀ j : ℕ, ℓ ≤ j → D.tape (D.head + j) = b) ∧
    ∀ ℓ : ℕ, (∀ j : ℕ, ℓ ≤ j → D.tape (D.head + j) = b) → d (Machine.readRight D ℓ) = out

/-- **Decoding some window of a halting tape.** Some window at and to the right of the head
decodes to `out`. This is the reading of the weaker classes, whose tape is nowhere blank and so
has no finite content of its own; the sources leave the convention for reading a weak machine's
output informal, and a decoding map may here use the length of the window it is given. -/
def DecodesWindow {m n : ℕ} (d : List (Fin n) → List ℕ) (D : Config m n) (out : List ℕ) : Prop :=
  ∃ ℓ : ℕ, d (Machine.readRight D ℓ) = out

/-- **Simulation of every machine and input under fixed backgrounds, a fixed halting convention
and a fixed reading of the output.** One encoding `e`, one pair of backgrounds `u`, `v`, one
halting predicate `stop` and one way `decodes` of reading the output, all independent of the
simulated machine and input, such that for every code `c` and input `x`: started on
`u^ω e(c, x) v^ω`, the machine `U` reaches a configuration satisfying `stop` exactly when the
machine of `c` halts on `x`, and every such configuration decodes to the output of `c` on `x`.

The simulated machines are the codes of `Cslib.Turing.Universal.Code`, whose `evalSteps c x T` is
the output of the machine of `c` on `x` after at most `T` steps, and `none` when it has not
halted by then. -/
def SimulatesAll {m n : ℕ} (U : Machine m n) (stop : Config m n → Prop)
    (decodes : Config m n → List ℕ → Prop) (e : Code × List Bool → List (Fin n))
    (u v : List (Fin n)) : Prop :=
  ∀ (c : Code) (x : List Bool),
    ((∃ k D, U.run (initialConfig U u (e (c, x)) v) k = some D ∧ stop D)
        ↔ ∃ T, (Code.evalSteps c x T).isSome) ∧
      ∀ k D, U.run (initialConfig U u (e (c, x)) v) k = some D → stop D →
        ∀ T out, Code.evalSteps c x T = some out → decodes D out

/-- **The explicit halting transition is a local convention**, of radius `0`: it depends only on
the state and the scanned symbol. -/
theorem isLocalConvention_step_eq_none {m n : ℕ} (U : Machine m n) :
    IsLocalConvention fun D => U.step D = none := by
  classical
  refine ⟨0, {p | U.trans p.1 (p.2 ⟨0, by omega⟩) = none}, fun D => ?_⟩
  have h : D.head + ((⟨0, by omega⟩ : Fin (2 * 0 + 1)) : ℕ) - ((0 : ℕ) : ℤ) = D.head := by
    simp
  simp only [Machine.step, Set.mem_ofPred_eq, Option.map_eq_none_iff, h]

/-- **Strong, or standard, universality.** A machine of `TM(m, n)` is strongly universal if one
computable encoding and one computable decoding serve every machine and input on the finitely
initialized blank-background tape `b^ω e(M, x) b^ω`, halting by an explicit halting transition
exactly when the simulated machine halts, and decoding to its output.

Source: D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
*Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1, and Y. Rogozhin,
"Small universal Turing machines", *Theoretical Computer Science* 168(2):215–240, 1996,
Section 1. -/
def IsStronglyUniversal {m n : ℕ} (U : Machine m n) : Prop :=
  ∃ (e : Code × List Bool → List (Fin n)) (d : List (Fin n) → List ℕ),
    Computable e ∧ Computable d ∧
      SimulatesAll U (fun D => U.step D = none) (DecodesContent U.blank d) e [] []

/-- **Semi-weak universality.** One infinite side of the initial tape carries a fixed nonempty
word repeated and the other is blank: the machine simulates every machine and input on
`u^ω e(M, x) b^ω`, or symmetrically on `b^ω e(M, x) v^ω`, with the word independent of the
simulated machine and input. Termination is signalled either by an explicit halting transition or
by a fixed halting convention, which the sources take to be computable.

Source: D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
*Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1. -/
def IsSemiWeaklyUniversal {m n : ℕ} (U : Machine m n) : Prop :=
  ∃ (e : Code × List Bool → List (Fin n)) (d : List (Fin n) → List ℕ)
    (w : List (Fin n)) (stop : Config m n → Prop),
    Computable e ∧ Computable d ∧ w ≠ [] ∧ IsLocalConvention stop ∧
      (SimulatesAll U stop (DecodesWindow d) e w [] ∨
        SimulatesAll U stop (DecodesWindow d) e [] w)

/-- **Weak universality.** Both infinite ends of the initial tape are periodic: the machine
simulates every machine and input on `u^ω e(M, x) v^ω` for fixed nonempty words `u` and `v`
independent of the simulated machine and input. The smallest weak machines have no explicit
halting transition and signal termination by a fixed halting convention instead, which the
sources take to be computable.

Source: D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
*Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1. -/
def IsWeaklyUniversal {m n : ℕ} (U : Machine m n) : Prop :=
  ∃ (e : Code × List Bool → List (Fin n)) (d : List (Fin n) → List ℕ)
    (u v : List (Fin n)) (stop : Config m n → Prop),
    Computable e ∧ Computable d ∧ u ≠ [] ∧ v ≠ [] ∧ IsLocalConvention stop ∧
      SimulatesAll U stop (DecodesWindow d) e u v

end Cslib.Turing.Universal.StateSymbol
