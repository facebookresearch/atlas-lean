/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import Mathlib.Logic.Function.Basic

/-!
# The core language of log-space register programs

The language that the compiler of `LogReg` programs translates to multi-tape machines. Its
state is the position of the input head together with `k` registers holding natural numbers, and
its primitives are the ones a multi-tape machine performs directly on registers stored in binary
on its work tapes: increment or decrement one register, and move the input head one cell. Branches
and while loops test whether a register is nonzero or odd (the first cell of its tape) and whether
the input symbol under the head is blank or `true`.

The input head position is a `Fin (x.length + 2)`, as in CSLib's configurations
(`Turing.Cfg`): position `0` is the blank cell before the input, positions `1, …, x.length` hold
the input symbols, and position `x.length + 1` is the blank cell after it. Moves are clamped to
these cells by `Turing.moveInputPos`.

The bound `B` of `Exec x B` bounds the registers that are incremented or decremented, which is
what bounds the work-tape cells the machine visits.

## Main definitions

* `Cslib.Complexity.LogReg.Core.Stmt`: core programs over `k` registers.
* `Cslib.Complexity.LogReg.Core.Exec`: their bounded big-step semantics.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg.Core

open Function Turing

/-- **The input symbol under the head.** On input `x` with the head at position `h`, the symbol
`x[h - 1]` when `1 ≤ h ≤ x.length`, and `none` (blank) at either end. -/
def inputAt (x : List Bool) (h : Fin (x.length + 2)) : Option Bool :=
  if h.val = 0 then none else x[h.val - 1]?

/-- **Core tests.** `nz i` tests $r_i \ne 0$, `odd i` tests whether $r_i$ is odd, `inBlank` tests
whether the input symbol under the head is blank, `inTrue` whether it is `true`, and `not t`
negates `t`. -/
inductive Test (k : ℕ) where
  | nz (i : Fin k)
  | odd (i : Fin k)
  | inBlank
  | inTrue
  | not (t : Test k)
  deriving DecidableEq

/-- **Evaluation of a core test** on input `x`, with the input head at `h` and registers `τ`. -/
def Test.eval {k : ℕ} (x : List Bool) (h : Fin (x.length + 2)) (τ : Fin k → ℕ) : Test k → Bool
  | .nz i => τ i != 0
  | .odd i => τ i % 2 == 1
  | .inBlank => (inputAt x h).isNone
  | .inTrue => inputAt x h == some true
  | .not t => !t.eval x h τ

/-- **Core programs** over `k` registers: the empty statement, `inc i` ($r_i := r_i + 1$),
`dec i` ($r_i := r_i \mathbin{\dot-} 1$), moving the input head one cell `left` or `right`,
sequencing, branching and while loops on core tests. -/
inductive Stmt (k : ℕ) where
  | skip
  | inc (i : Fin k)
  | dec (i : Fin k)
  | left
  | right
  | seq (s u : Stmt k)
  | ite (t : Test k) (s u : Stmt k)
  | loop (t : Test k) (body : Stmt k)
  deriving DecidableEq

/-- **Bounded big-step semantics of core programs.** `Exec x B p h τ h' τ'`: on input `x`, the
core program `p`, started with the input head at `h` and registers `τ`, terminates with the head
at `h'` and registers `τ'`; every register that is incremented reaches a value below `B`, and
every register that is decremented starts below `B`. -/
inductive Exec {k : ℕ} (x : List Bool) (B : ℕ) :
    Stmt k → Fin (x.length + 2) → (Fin k → ℕ) → Fin (x.length + 2) → (Fin k → ℕ) → Prop
  | skip {h : Fin (x.length + 2)} {τ : Fin k → ℕ} : Exec x B .skip h τ h τ
  | inc {i : Fin k} {h : Fin (x.length + 2)} {τ : Fin k → ℕ} :
      τ i + 1 < B → Exec x B (.inc i) h τ h (update τ i (τ i + 1))
  | dec {i : Fin k} {h : Fin (x.length + 2)} {τ : Fin k → ℕ} :
      τ i < B → Exec x B (.dec i) h τ h (update τ i (τ i - 1))
  | left {h : Fin (x.length + 2)} {τ : Fin k → ℕ} : Exec x B .left h τ (moveInputPos h .neg) τ
  | right {h : Fin (x.length + 2)} {τ : Fin k → ℕ} : Exec x B .right h τ (moveInputPos h .pos) τ
  | seq {s u : Stmt k} {h h₁ h₂ : Fin (x.length + 2)} {τ τ₁ τ₂ : Fin k → ℕ} :
      Exec x B s h τ h₁ τ₁ → Exec x B u h₁ τ₁ h₂ τ₂ → Exec x B (.seq s u) h τ h₂ τ₂
  | iteTrue {t : Test k} {s u : Stmt k} {h h' : Fin (x.length + 2)} {τ τ' : Fin k → ℕ} :
      t.eval x h τ = true → Exec x B s h τ h' τ' → Exec x B (.ite t s u) h τ h' τ'
  | iteFalse {t : Test k} {s u : Stmt k} {h h' : Fin (x.length + 2)} {τ τ' : Fin k → ℕ} :
      t.eval x h τ = false → Exec x B u h τ h' τ' → Exec x B (.ite t s u) h τ h' τ'
  | loopFalse {t : Test k} {body : Stmt k} {h : Fin (x.length + 2)} {τ : Fin k → ℕ} :
      t.eval x h τ = false → Exec x B (.loop t body) h τ h τ
  | loopTrue {t : Test k} {body : Stmt k} {h h₁ h₂ : Fin (x.length + 2)}
      {τ τ₁ τ₂ : Fin k → ℕ} :
      t.eval x h τ = true → Exec x B body h τ h₁ τ₁ → Exec x B (.loop t body) h₁ τ₁ h₂ τ₂ →
        Exec x B (.loop t body) h τ h₂ τ₂

end Cslib.Complexity.LogReg.Core
