/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic

set_option autoImplicit false

/-!
# µASM: a core assembly language with leakage observations

The non-speculative semantics of µASM with leakage observations: syntax,
programs, configurations, the single-step evaluation relation emitting `load`,
`store` and `pc` observations, and runs with their observation traces. The
trace `(⟦p⟧)(σ)` of the run from an initial configuration is stated as
`muAsmTrace`, which returns the trace together with its run-membership
witness; only terminating programs are considered.

Source: M. Guarnieri, B. Köpf, J. F. Morales, J. Reineke and A. Sánchez,
"Spectector: Principled detection of speculative information flows",
*Proceedings of the 41st IEEE Symposium on Security and Privacy (S&P 2020)*,
extended version arXiv:1812.08639, <https://arxiv.org/abs/1812.08639>.
-/

@[expose] public section

namespace Cslib.MuAsmLeakageWanted

/-- **µASM values** `ℕ ∪ {⊥}`: `none` is `⊥`, `some n` is the natural `n`. -/
abbrev MuAsmVal := Option ℕ

/-- **µASM expressions** (source, Figure 4): constants, register reads, and
unary and binary operators from the operator families `UnOp` and `BinOp`. -/
inductive MuAsmExpr (Reg UnOp BinOp : Type*) where
  | const : MuAsmVal → MuAsmExpr Reg UnOp BinOp
  | var : Reg → MuAsmExpr Reg UnOp BinOp
  | unop : UnOp → MuAsmExpr Reg UnOp BinOp → MuAsmExpr Reg UnOp BinOp
  | binop : BinOp → MuAsmExpr Reg UnOp BinOp → MuAsmExpr Reg UnOp BinOp →
      MuAsmExpr Reg UnOp BinOp

/-- **Expression evaluation** `⟦e⟧(a)` under a register assignment `a`. -/
def MuAsmExpr.eval (Reg UnOp BinOp : Type*)
    (evalUnop : UnOp → MuAsmVal → MuAsmVal)
    (evalBinop : BinOp → MuAsmVal → MuAsmVal → MuAsmVal)
    (a : Reg → MuAsmVal) : MuAsmExpr Reg UnOp BinOp → MuAsmVal
  | .const v => v
  | .var x => a x
  | .unop f e => evalUnop f (MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop a e)
  | .binop f e₁ e₂ => evalBinop f
      (MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop a e₁)
      (MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop a e₂)

/-- **µASM instructions**: `skip`, assignment `x ← e`, conditional assignment
`x ←[e'?] e`, `load x, e`, `store x, e`, branch `beqz x, ℓ` (target a value,
possibly `⊥`), indirect jump `jmp e`, and the speculation barrier `spbarr`. -/
inductive MuAsmInstr (Reg UnOp BinOp : Type*) where
  | skip : MuAsmInstr Reg UnOp BinOp
  | assign : Reg → MuAsmExpr Reg UnOp BinOp → MuAsmInstr Reg UnOp BinOp
  | condAssign : Reg → MuAsmExpr Reg UnOp BinOp → MuAsmExpr Reg UnOp BinOp →
      MuAsmInstr Reg UnOp BinOp
  | load : Reg → MuAsmExpr Reg UnOp BinOp → MuAsmInstr Reg UnOp BinOp
  | store : Reg → MuAsmExpr Reg UnOp BinOp → MuAsmInstr Reg UnOp BinOp
  | beqz : Reg → MuAsmVal → MuAsmInstr Reg UnOp BinOp
  | jmp : MuAsmExpr Reg UnOp BinOp → MuAsmInstr Reg UnOp BinOp
  | spbarr : MuAsmInstr Reg UnOp BinOp

/-- **µASM programs**: finite sets of labelled instructions with distinct
labels, an instruction labelled `0`, and no branch `n : beqz x, n + 1`. -/
structure MuAsmProgram (Reg UnOp BinOp : Type*) where
  instrs : Finset (ℕ × MuAsmInstr Reg UnOp BinOp)
  no_dup : ∀ n i j, (n, i) ∈ instrs → (n, j) ∈ instrs → i = j
  has_zero : ∃ i, (0, i) ∈ instrs
  no_fallthrough : ∀ n x, (n, MuAsmInstr.beqz x (some (n + 1))) ∈ instrs → False

open Classical in
/-- **Instruction lookup** `p(n)`: the instruction labelled `n`, or `⊥`
(`none`) if there is none. -/
noncomputable def MuAsmProgram.lookup (Reg UnOp BinOp : Type*)
    (p : MuAsmProgram Reg UnOp BinOp) (n : ℕ) :
    Option (MuAsmInstr Reg UnOp BinOp) :=
  if h : ∃ i, (n, i) ∈ p.instrs then some (Classical.choose h) else none

/-- **µASM configurations** `σ = ⟨m, a⟩`: a memory `m : ℕ → ℕ ∪ {⊥}` and a
register assignment `a` with `⊥` only in `pc`, signalling termination. -/
structure MuAsmConfig (Reg : Type*) (pc : Reg) where
  mem : ℕ → MuAsmVal
  regs : Reg → MuAsmVal
  bot_only_pc : ∀ x, regs x = none → x = pc

/-- **Leakage observations**: memory reads `load n` and writes `store n`,
exposing the address, and `pc ℓ`, exposing the program counter. -/
inductive MuAsmObs where
  | load : ℕ → MuAsmObs
  | store : ℕ → MuAsmObs
  | pc : MuAsmVal → MuAsmObs

/-- **Non-speculative evaluation** `σ —o→ σ'`: executes `p(a(pc))`; `none`
marks a silent step. `skip` and `spbarr` advance `pc` silently. For a
destination `x ≠ pc` (no step otherwise): `x ← e` sets `x` to `⟦e⟧(a)`;
`x ←[e'?] e` sets `x` to `⟦e⟧(a)` if `⟦e'⟧(a) = 0` and leaves it unchanged
otherwise; `load x, e` sets `x` to `m(n)` for `n = ⟦e⟧(a)` and emits
`load n`; each advances `pc`, and only the load emits an observation.
`store x, e` writes `a(x)` at `n = ⟦e⟧(a)`, advances `pc` and emits
`store n`. `beqz x, ℓ` jumps to `ℓ` emitting `pc ℓ` if `a(x) = 0`, else
advances `pc` emitting `pc (a(pc) + 1)`. `jmp e` jumps to `⟦e⟧(a)` emitting
`pc`. If `p(a(pc)) = ⊥` the step sets `pc` to `⊥` silently. Each target is
pinned by equations on memory and registers, so a rule applies exactly when
its update keeps `⊥` out of registers other than `pc` (source, Figure 5 and
Appendix A, Figure 9). -/
inductive MuAsmStep (Reg UnOp BinOp : Type*) (pc : Reg) [DecidableEq Reg]
    (evalUnop : UnOp → MuAsmVal → MuAsmVal)
    (evalBinop : BinOp → MuAsmVal → MuAsmVal → MuAsmVal)
    (p : MuAsmProgram Reg UnOp BinOp) :
    MuAsmConfig Reg pc → Option MuAsmObs → MuAsmConfig Reg pc → Prop where
  | skip (σ σ' : MuAsmConfig Reg pc) (k : ℕ)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some .skip)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update σ.regs pc (some (k + 1))) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ none σ'
  | spbarr (σ σ' : MuAsmConfig Reg pc) (k : ℕ)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some .spbarr)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update σ.regs pc (some (k + 1))) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ none σ'
  | assign (σ σ' : MuAsmConfig Reg pc) (k : ℕ) (x : Reg)
      (e : MuAsmExpr Reg UnOp BinOp)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.assign x e))
      (hx : x ≠ pc)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update
        (Function.update σ.regs pc (some (k + 1))) x
        (MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop σ.regs e)) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ none σ'
  | condUpdateSat (σ σ' : MuAsmConfig Reg pc) (k : ℕ) (x : Reg)
      (e' e : MuAsmExpr Reg UnOp BinOp)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.condAssign x e' e))
      (hsat : MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop σ.regs e' =
        some 0)
      (hx : x ≠ pc)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update
        (Function.update σ.regs pc (some (k + 1))) x
        (MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop σ.regs e)) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ none σ'
  | condUpdateUnsat (σ σ' : MuAsmConfig Reg pc) (k : ℕ) (x : Reg)
      (e' e : MuAsmExpr Reg UnOp BinOp)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.condAssign x e' e))
      (hunsat : MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop σ.regs e' ≠
        some 0)
      (hx : x ≠ pc)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update σ.regs pc (some (k + 1))) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ none σ'
  | terminate (σ σ' : MuAsmConfig Reg pc) (k : ℕ)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = none)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update σ.regs pc none) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ none σ'
  | load (σ σ' : MuAsmConfig Reg pc) (k n : ℕ) (x : Reg)
      (e : MuAsmExpr Reg UnOp BinOp)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.load x e))
      (hx : x ≠ pc)
      (haddr : MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop σ.regs e =
        some n)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update
        (Function.update σ.regs pc (some (k + 1))) x (σ.mem n)) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ (some (.load n)) σ'
  | store (σ σ' : MuAsmConfig Reg pc) (k n : ℕ) (x : Reg)
      (e : MuAsmExpr Reg UnOp BinOp)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.store x e))
      (haddr : MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop σ.regs e =
        some n)
      (hmem : σ'.mem = Function.update σ.mem n (σ.regs x))
      (hregs : σ'.regs = Function.update σ.regs pc (some (k + 1))) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ (some (.store n)) σ'
  | beqzSat (σ σ' : MuAsmConfig Reg pc) (k : ℕ) (x : Reg) (ℓ : MuAsmVal)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.beqz x ℓ))
      (hz : σ.regs x = some 0)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update σ.regs pc ℓ) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ (some (.pc ℓ)) σ'
  | beqzUnsat (σ σ' : MuAsmConfig Reg pc) (k : ℕ) (x : Reg) (ℓ : MuAsmVal)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.beqz x ℓ))
      (hnz : σ.regs x ≠ some 0)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update σ.regs pc (some (k + 1))) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ
        (some (.pc (some (k + 1)))) σ'
  | jmp (σ σ' : MuAsmConfig Reg pc) (k : ℕ)
      (e : MuAsmExpr Reg UnOp BinOp) (ℓ : MuAsmVal)
      (hpc : σ.regs pc = some k)
      (hl : p.lookup Reg UnOp BinOp k = some (.jmp e))
      (heval : MuAsmExpr.eval Reg UnOp BinOp evalUnop evalBinop σ.regs e = ℓ)
      (hmem : σ'.mem = σ.mem)
      (hregs : σ'.regs = Function.update σ.regs pc ℓ) :
      MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ (some (.pc ℓ)) σ'

/-- **Initial configurations**: `a(pc) = 0`. -/
def MuAsmInitial (Reg : Type*) (pc : Reg) (σ : MuAsmConfig Reg pc) : Prop :=
  σ.regs pc = some 0

/-- **Final configurations**: `a(pc) = ⊥`. -/
def MuAsmFinal (Reg : Type*) (pc : Reg) (σ : MuAsmConfig Reg pc) : Prop :=
  σ.regs pc = none

/-- **Multi-step evaluation** `σ —τ→* σ'` with observation trace `τ`: silent
steps contribute nothing. -/
inductive MuAsmStar (Reg UnOp BinOp : Type*) (pc : Reg) [DecidableEq Reg]
    (evalUnop : UnOp → MuAsmVal → MuAsmVal)
    (evalBinop : BinOp → MuAsmVal → MuAsmVal → MuAsmVal)
    (p : MuAsmProgram Reg UnOp BinOp) :
    MuAsmConfig Reg pc → List MuAsmObs → MuAsmConfig Reg pc → Prop where
  | refl (σ : MuAsmConfig Reg pc) :
      MuAsmStar Reg UnOp BinOp pc evalUnop evalBinop p σ [] σ
  | tail (σ σ' σ'' : MuAsmConfig Reg pc) (o : Option MuAsmObs)
      (τ : List MuAsmObs)
      (h : MuAsmStep Reg UnOp BinOp pc evalUnop evalBinop p σ o σ')
      (t : MuAsmStar Reg UnOp BinOp pc evalUnop evalBinop p σ' τ σ'') :
      MuAsmStar Reg UnOp BinOp pc evalUnop evalBinop p σ (o.toList ++ τ) σ''

/-- **Runs**: triples `⟨σ, τ, σ'⟩` with `σ` initial, `σ —τ→* σ'` and `σ'`
final. -/
def MuAsmIsRun (Reg UnOp BinOp : Type*) (pc : Reg) [DecidableEq Reg]
    (evalUnop : UnOp → MuAsmVal → MuAsmVal)
    (evalBinop : BinOp → MuAsmVal → MuAsmVal → MuAsmVal)
    (p : MuAsmProgram Reg UnOp BinOp)
    (σ : MuAsmConfig Reg pc) (τ : List MuAsmObs) (σ' : MuAsmConfig Reg pc) :
    Prop :=
  MuAsmInitial Reg pc σ ∧
    MuAsmStar Reg UnOp BinOp pc evalUnop evalBinop p σ τ σ' ∧
    MuAsmFinal Reg pc σ'

/-- **Program denotation** `(⟦p⟧)`: the set of runs of `p`. -/
def muAsmRuns (Reg UnOp BinOp : Type*) (pc : Reg) [DecidableEq Reg]
    (evalUnop : UnOp → MuAsmVal → MuAsmVal)
    (evalBinop : BinOp → MuAsmVal → MuAsmVal → MuAsmVal)
    (p : MuAsmProgram Reg UnOp BinOp) :
    Set (MuAsmConfig Reg pc × List MuAsmObs × MuAsmConfig Reg pc) :=
  {r | MuAsmIsRun Reg UnOp BinOp pc evalUnop evalBinop p r.1 r.2.1 r.2.2}

/-- **Non-speculative trace** `(⟦p⟧)(σ)`: for an initial configuration `σ`,
the trace of the run from `σ`, returned together with the witness that some
final `σ'` makes `⟨σ, τ, σ'⟩` a run of `p`, i.e. `⟨σ, τ, σ'⟩ ∈ (⟦p⟧)`. Only
terminating programs are considered, so `hterm` requires every initial
configuration to have a terminating run, and the run from `σ` is obtained
from `hterm σ hσ`. Source: Spectector, Section III-B (runs and traces). -/
public def_wanted muAsmTrace (Reg UnOp BinOp : Type*) (pc : Reg)
    [DecidableEq Reg]
    (evalUnop : UnOp → MuAsmVal → MuAsmVal)
    (evalBinop : BinOp → MuAsmVal → MuAsmVal → MuAsmVal)
    (p : MuAsmProgram Reg UnOp BinOp) (σ : MuAsmConfig Reg pc)
    (hσ : MuAsmInitial Reg pc σ)
    (hterm : ∀ σ₀, MuAsmInitial Reg pc σ₀ → ∃ τ σ',
      MuAsmIsRun Reg UnOp BinOp pc evalUnop evalBinop p σ₀ τ σ') :
    {τ : List MuAsmObs //
      ∃ σ', MuAsmIsRun Reg UnOp BinOp pc evalUnop evalBinop p σ τ σ'}

end Cslib.MuAsmLeakageWanted
