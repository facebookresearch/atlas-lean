/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finmap

/-!
# An ML fragment with integer references

The syntax uses de Bruijn indices: functions and `let` bind index `0`; recursive functions
bind their argument at `0` and themselves at `1`. Natural numbers name the countably infinite
set of locations. States are Mathlib finite maps with integer entries. Evaluation is
call-by-value, left to right, and substitutes values into function and `let` bodies.

The binding operations follow the de Bruijn pattern in
`WantedExt.ComputerScience.BooleanPCFReachabilityWanted`.
-/

@[expose] public section

namespace Cslib.Languages.MLIntegerReferences

/-- The types of the fragment; references contain only integers. -/
inductive Ty where
  | bool
  | int
  | unit
  | prod (left right : Ty)
  | fn (argument result : Ty)
  | intRef

/-- Integer equality, addition, and subtraction. -/
inductive IntOp where
  | eq
  | add
  | sub

/-- Location names, with no bound on the supply of fresh names. -/
abbrev Loc := Nat

/-- Expressions; `lam`, `recFun`, and `letIn` bind one, two, and one variables, respectively. -/
inductive Expr where
  | var (index : Nat)
  | bool (value : Bool)
  | int (value : Int)
  | unit
  | loc (location : Loc)
  | ite (condition yes no : Expr)
  | intOp (op : IntOp) (left right : Expr)
  | deref (reference : Expr)
  | assign (reference value : Expr)
  | ref (value : Expr)
  | locEq (left right : Expr)
  | seq (first second : Expr)
  | pair (left right : Expr)
  | fst (pair : Expr)
  | snd (pair : Expr)
  | lam (argument : Ty) (body : Expr)
  | recFun (argument : Ty) (body : Expr)
  | app (function argument : Expr)
  | letIn (value body : Expr)

/-- The result type of an integer operation. -/
def IntOp.resultTy : IntOp → Ty
  | .eq => .bool
  | .add | .sub => .int

/-- The constant returned by an integer operation. -/
def IntOp.eval (op : IntOp) (m n : Int) : Expr :=
  match op with
  | .eq => .bool (decide (m = n))
  | .add => .int (m + n)
  | .sub => .int (m - n)

/-- A state is a finite map from locations to integers. -/
abbrev State := Finmap (fun _ : Loc => Int)

/-- Whether every variable occurrence is bound by the surrounding `depth` binders. -/
def Expr.Scoped (depth : Nat) : Expr → Prop
  | .var i => i < depth
  | .bool _ | .int _ | .unit | .loc _ => True
  | .ite c a b => c.Scoped depth ∧ a.Scoped depth ∧ b.Scoped depth
  | .intOp _ a b | .assign a b | .locEq a b | .seq a b | .pair a b | .app a b =>
      a.Scoped depth ∧ b.Scoped depth
  | .deref a | .ref a | .fst a | .snd a => a.Scoped depth
  | .lam _ b => b.Scoped (depth + 1)
  | .recFun _ b => b.Scoped (depth + 2)
  | .letIn a b => a.Scoped depth ∧ b.Scoped (depth + 1)

/-- An expression with no free value identifiers. Location names are constants. -/
def Expr.Closed (e : Expr) : Prop := e.Scoped 0

/-- All locations occurring in an expression, including inside function bodies. -/
def Expr.locations : Expr → Finset Loc
  | .var _ | .bool _ | .int _ | .unit => ∅
  | .loc l => {l}
  | .ite c a b => c.locations ∪ a.locations ∪ b.locations
  | .intOp _ a b | .assign a b | .locEq a b | .seq a b | .pair a b | .app a b =>
      a.locations ∪ b.locations
  | .deref a | .ref a | .fst a | .snd a => a.locations
  | .lam _ b | .recFun _ b => b.locations
  | .letIn a b => a.locations ∪ b.locations

/-- Lift a renaming through one binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Rename free indices, lifting through each binder. -/
def Expr.rename (ρ : Nat → Nat) : Expr → Expr
  | .var i => .var (ρ i)
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit
  | .loc l => .loc l
  | .ite c a b => .ite (c.rename ρ) (a.rename ρ) (b.rename ρ)
  | .intOp op a b => .intOp op (a.rename ρ) (b.rename ρ)
  | .deref a => .deref (a.rename ρ)
  | .assign a b => .assign (a.rename ρ) (b.rename ρ)
  | .ref a => .ref (a.rename ρ)
  | .locEq a b => .locEq (a.rename ρ) (b.rename ρ)
  | .seq a b => .seq (a.rename ρ) (b.rename ρ)
  | .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | .fst a => .fst (a.rename ρ)
  | .snd a => .snd (a.rename ρ)
  | .lam t b => .lam t (b.rename (liftRen ρ))
  | .recFun t b => .recFun t (b.rename (liftRen (liftRen ρ)))
  | .app a b => .app (a.rename ρ) (b.rename ρ)
  | .letIn a b => .letIn (a.rename ρ) (b.rename (liftRen ρ))

/-- Lift a substitution through one binder without capturing its free variables. -/
def liftSub (σ : Nat → Expr) : Nat → Expr
  | 0 => .var 0
  | i + 1 => (σ i).rename Nat.succ

/-- Capture-avoiding simultaneous substitution for free value identifiers. -/
def Expr.subst (σ : Nat → Expr) : Expr → Expr
  | .var i => σ i
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit
  | .loc l => .loc l
  | .ite c a b => .ite (c.subst σ) (a.subst σ) (b.subst σ)
  | .intOp op a b => .intOp op (a.subst σ) (b.subst σ)
  | .deref a => .deref (a.subst σ)
  | .assign a b => .assign (a.subst σ) (b.subst σ)
  | .ref a => .ref (a.subst σ)
  | .locEq a b => .locEq (a.subst σ) (b.subst σ)
  | .seq a b => .seq (a.subst σ) (b.subst σ)
  | .pair a b => .pair (a.subst σ) (b.subst σ)
  | .fst a => .fst (a.subst σ)
  | .snd a => .snd (a.subst σ)
  | .lam t b => .lam t (b.subst (liftSub σ))
  | .recFun t b => .recFun t (b.subst (liftSub (liftSub σ)))
  | .app a b => .app (a.subst σ) (b.subst σ)
  | .letIn a b => .letIn (a.subst σ) (b.subst (liftSub σ))

/-- Substitute for index `0` and remove its binder. -/
def single (v : Expr) : Nat → Expr
  | 0 => v
  | i + 1 => .var i

/-- Simultaneously substitute the argument at `0` and recursive function at `1`. -/
def recursiveSub (argument function : Expr) : Nat → Expr
  | 0 => argument
  | 1 => function
  | i + 2 => .var i

/-- Closed canonical forms, including closed ordinary and recursive functions. -/
inductive Canonical : Expr → Prop where
  | bool (b : Bool) : Canonical (.bool b)
  | int (n : Int) : Canonical (.int n)
  | unit : Canonical .unit
  | loc (l : Loc) : Canonical (.loc l)
  | pair {a b : Expr} : Canonical a → Canonical b → Canonical (.pair a b)
  | lam {t : Ty} {b : Expr} : b.Scoped 1 → Canonical (.lam t b)
  | recFun {t : Ty} {b : Expr} : b.Scoped 2 → Canonical (.recFun t b)

/-- Syntax-directed type assignment, with contexts listing the types of indices `0, 1, …`. -/
inductive HasType : List Ty → Expr → Ty → Prop where
  | var {Γ : List Ty} {i : Nat} {t : Ty} :
      Γ[i]? = some t → HasType Γ (.var i) t
  | bool {Γ : List Ty} (b : Bool) : HasType Γ (.bool b) .bool
  | int {Γ : List Ty} (n : Int) : HasType Γ (.int n) .int
  | unit {Γ : List Ty} : HasType Γ .unit .unit
  | loc {Γ : List Ty} (l : Loc) : HasType Γ (.loc l) .intRef
  | ite {Γ : List Ty} {c a b : Expr} {t : Ty} :
      HasType Γ c .bool → HasType Γ a t → HasType Γ b t → HasType Γ (.ite c a b) t
  | intOp {Γ : List Ty} {op : IntOp} {a b : Expr} :
      HasType Γ a .int → HasType Γ b .int → HasType Γ (.intOp op a b) op.resultTy
  | deref {Γ : List Ty} {a : Expr} :
      HasType Γ a .intRef → HasType Γ (.deref a) .int
  | assign {Γ : List Ty} {a b : Expr} :
      HasType Γ a .intRef → HasType Γ b .int → HasType Γ (.assign a b) .unit
  | ref {Γ : List Ty} {a : Expr} : HasType Γ a .int → HasType Γ (.ref a) .intRef
  | locEq {Γ : List Ty} {a b : Expr} :
      HasType Γ a .intRef → HasType Γ b .intRef → HasType Γ (.locEq a b) .bool
  | seq {Γ : List Ty} {a b : Expr} {t₁ t₂ : Ty} :
      HasType Γ a t₁ → HasType Γ b t₂ → HasType Γ (.seq a b) t₂
  | pair {Γ : List Ty} {a b : Expr} {t₁ t₂ : Ty} :
      HasType Γ a t₁ → HasType Γ b t₂ → HasType Γ (.pair a b) (.prod t₁ t₂)
  | fst {Γ : List Ty} {a : Expr} {t₁ t₂ : Ty} :
      HasType Γ a (.prod t₁ t₂) → HasType Γ (.fst a) t₁
  | snd {Γ : List Ty} {a : Expr} {t₁ t₂ : Ty} :
      HasType Γ a (.prod t₁ t₂) → HasType Γ (.snd a) t₂
  | lam {Γ : List Ty} {b : Expr} {t₁ t₂ : Ty} :
      HasType (t₁ :: Γ) b t₂ → HasType Γ (.lam t₁ b) (.fn t₁ t₂)
  | recFun {Γ : List Ty} {b : Expr} {t₁ t₂ : Ty} :
      HasType (t₁ :: .fn t₁ t₂ :: Γ) b t₂ → HasType Γ (.recFun t₁ b) (.fn t₁ t₂)
  | app {Γ : List Ty} {a b : Expr} {t₁ t₂ : Ty} :
      HasType Γ a (.fn t₁ t₂) → HasType Γ b t₁ → HasType Γ (.app a b) t₂
  | letIn {Γ : List Ty} {a b : Expr} {t₁ t₂ : Ty} :
      HasType Γ a t₁ → HasType (t₁ :: Γ) b t₂ → HasType Γ (.letIn a b) t₂

/-- Programs of type `t` are expressions typed in the empty context. -/
def Prog (t : Ty) : Set Expr := {e | HasType [] e t}

/-- The big-step rules before restricting initial configurations to closed, valid expressions. -/
inductive EvalRules : State → Expr → Expr → State → Prop where
  | value {s : State} {v : Expr} : Canonical v → EvalRules s v v s
  | ite {s s₁ s₂ : State} {c a b v : Expr} {test : Bool} :
      EvalRules s c (.bool test) s₁ → EvalRules s₁ (if test then a else b) v s₂ →
      EvalRules s (.ite c a b) v s₂
  | intOp {s s₁ s₂ : State} {op : IntOp} {a b : Expr} {m n : Int} :
      EvalRules s a (.int m) s₁ → EvalRules s₁ b (.int n) s₂ →
      EvalRules s (.intOp op a b) (op.eval m n) s₂
  | deref {s s₁ : State} {a : Expr} {l : Loc} {n : Int} :
      EvalRules s a (.loc l) s₁ → s₁.lookup l = some n →
      EvalRules s (.deref a) (.int n) s₁
  | assign {s s₁ s₂ : State} {a b : Expr} {l : Loc} {n : Int} :
      EvalRules s a (.loc l) s₁ → EvalRules s₁ b (.int n) s₂ → l ∈ s₂.keys →
      EvalRules s (.assign a b) .unit (s₂.insert l n)
  | ref {s s₁ : State} {a : Expr} {n : Int} {l : Loc} :
      EvalRules s a (.int n) s₁ → l ∉ s₁.keys →
      EvalRules s (.ref a) (.loc l) (s₁.insert l n)
  | locEq {s s₁ s₂ : State} {a b : Expr} {l k : Loc} :
      EvalRules s a (.loc l) s₁ → EvalRules s₁ b (.loc k) s₂ →
      EvalRules s (.locEq a b) (.bool (decide (l = k))) s₂
  | seq {s s₁ s₂ : State} {a b u v : Expr} :
      EvalRules s a u s₁ → EvalRules s₁ b v s₂ → EvalRules s (.seq a b) v s₂
  | pair {s s₁ s₂ : State} {a b u v : Expr} :
      EvalRules s a u s₁ → EvalRules s₁ b v s₂ → EvalRules s (.pair a b) (.pair u v) s₂
  | fst {s s₁ : State} {a u v : Expr} :
      EvalRules s a (.pair u v) s₁ → EvalRules s (.fst a) u s₁
  | snd {s s₁ : State} {a u v : Expr} :
      EvalRules s a (.pair u v) s₁ → EvalRules s (.snd a) v s₁
  | app {s s₁ s₂ s₃ : State} {a b body u v : Expr} {t : Ty} :
      EvalRules s a (.lam t body) s₁ → EvalRules s₁ b u s₂ →
      EvalRules s₂ (body.subst (single u)) v s₃ → EvalRules s (.app a b) v s₃
  | appRec {s s₁ s₂ s₃ : State} {a b body u v : Expr} {t : Ty} :
      EvalRules s a (.recFun t body) s₁ → EvalRules s₁ b u s₂ →
      EvalRules s₂ (body.subst (recursiveSub u (.recFun t body))) v s₃ →
      EvalRules s (.app a b) v s₃
  | letIn {s s₁ s₂ : State} {a body u v : Expr} :
      EvalRules s a u s₁ → EvalRules s₁ (body.subst (single u)) v s₂ →
      EvalRules s (.letIn a body) v s₂

/-- Evaluation `s, e ⇒ v, s'` on closed expressions whose locations are in the initial state. -/
inductive Eval : State → Expr → Expr → State → Prop where
  | intro {s s' : State} {e v : Expr} :
      e.Closed → e.locations ⊆ s.keys → EvalRules s e v s' → Eval s e v s'

/-- **Type soundness for the ML fragment with integer references.** Evaluation produces a
closed canonical form whose locations belong to the final state, never removes an initial
location, and preserves every type assigned in the empty context. The type-preservation
clause is `∀ t, HasType [] e t → HasType [] v t`, equivalently preservation for `Prog t`.

Locations are represented by `Nat`, a countably infinite set, and all finite integer-valued
states are allowed. Allocation may choose any location outside the intermediate state's domain.
The result makes no termination claim.

Source: A. M. Pitts, *Operational semantics and program equivalence*, in G. Barthe, P. Dybjer,
L. Pinto and J. Saraiva (eds.), *Applied Semantics*, LNCS 2395, Springer, 2002, 378–412,
https://doi.org/10.1007/3-540-45699-6_8, Section 3 (Figures 2 and 3) and Appendix A.1–A.4,
including Theorem A.1 (type soundness). -/
theorem_wanted eval_typeSoundness (s s' : State) (e v : Expr) (h_eval : Eval s e v s') :
    v.Closed ∧ Canonical v ∧ v.locations ⊆ s'.keys ∧ s.keys ⊆ s'.keys ∧
      ∀ t : Ty, HasType [] e t → HasType [] v t

end Cslib.Languages.MLIntegerReferences
