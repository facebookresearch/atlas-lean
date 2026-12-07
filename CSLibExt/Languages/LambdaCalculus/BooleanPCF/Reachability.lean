/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

/-!
# Boolean PCF and its reachability problem

Boolean PCF is the simply typed call-by-value λ-calculus over the base types `unit` and `bool`
with recursion, conditionals and an error command `fail`. Its reachability problem asks, for a
closed expression `M` of base type, whether `M ⟶* fail`.

This file follows Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda
Calculus*, POPL 2025 (arXiv:2411.06086v2), Section 2.1 and Definition 2.1:

* types `τ ::= b | τ₁ → τ₂` over the base types `b ::= unit | bool`, as the simple types
  `Stlc.Ty BaseTy` of the de Bruijn simply typed λ-calculus;
* expressions `M ::= fail | V | x | M₁ M₂ | fix(f, x, M) | if M₀ then M₁ else M₂` and values
  `V ::= () | true | false | λx.M` (`Expr`, `Expr.IsValue`), with variables as de Bruijn indices;
* the standard simple typing, with `fail` of every type (`HasType`);
* call-by-value reduction in the evaluation contexts `E ::= [] | E M | V E | if E then M₁ else M₂`
  (`ECtx`, `HeadStep`, `Step`), and its reflexive transitive closure (`Steps`);
* the programs, closed expressions of base type (`IsProgram`);
* the reachability problem itself (`reachabilityProblem`): its instances are the programs and its
  yes-instances are the programs `M` with `M ⟶* fail`.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.BooleanPCF

open scoped CslibStlc

/-- **Base types of Boolean PCF.** The base types of Boolean PCF are $\mathbf{unit}$ and
$\mathbf{bool}$. -/
inductive BaseTy where
  /-- The base type $\mathbf{unit}$, whose only value is $()$. -/
  | unit
  /-- The base type $\mathbf{bool}$, whose values are $\mathbf{true}$ and $\mathbf{false}$. -/
  | bool
  deriving DecidableEq, Repr

/-- **Types of Boolean PCF.** The types of Boolean PCF are $\tau ::= b \mid \tau_1 \to \tau_2$
for base types $b \in \{\mathbf{unit}, \mathbf{bool}\}$: the simple types over `BaseTy`. -/
abbrev Ty := Stlc.Ty BaseTy

/-- The base type $\mathbf{unit}$ as a type of Boolean PCF. -/
abbrev Ty.unit : Ty := .base .unit

/-- The base type $\mathbf{bool}$ as a type of Boolean PCF. -/
abbrev Ty.bool : Ty := .base .bool

/-- **Expressions of Boolean PCF.** The expressions are
$M ::= \mathbf{fail} \mid V \mid x \mid M_1\,M_2 \mid \mathbf{fix}(f, x, M) \mid
\mathbf{if}\ M_0\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$ with values
$V ::= () \mid \mathbf{true} \mid \mathbf{false} \mid \lambda x.M$. Variables are de Bruijn
indices: `lam M` binds index `0` in `M`, and `fix M` is $\mathbf{fix}(f, x, M)$, the recursive
function $f$ with $f(x) = M$, binding $x$ as index `0` and $f$ as index `1` in `M`. -/
inductive Expr where
  /-- The error command $\mathbf{fail}$, the target of reachability. -/
  | fail
  /-- The unit value $()$. -/
  | unit
  /-- The Boolean value $\mathbf{true}$. -/
  | tt
  /-- The Boolean value $\mathbf{false}$. -/
  | ff
  /-- The abstraction $\lambda x.M$, binding index `0` in its body. -/
  | lam (body : Expr)
  /-- The variable with de Bruijn index `i`. -/
  | var (i : ℕ)
  /-- The application $M_1\,M_2$. -/
  | app (M₁ M₂ : Expr)
  /-- The recursive function $\mathbf{fix}(f, x, M)$, binding $x$ as index `0` and $f$ as index
  `1` in its body. -/
  | fix (body : Expr)
  /-- The conditional $\mathbf{if}\ M_0\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$. -/
  | ite (M₀ M₁ M₂ : Expr)
  deriving DecidableEq, Repr

namespace Expr

/-- **Values of Boolean PCF.** The values are $V ::= () \mid \mathbf{true} \mid \mathbf{false}
\mid \lambda x.M$. -/
inductive IsValue : Expr → Prop where
  | unit : IsValue .unit
  | tt : IsValue .tt
  | ff : IsValue .ff
  | lam (M : Expr) : IsValue (.lam M)

/-- Lifting of a renaming of de Bruijn indices under one binder: it fixes `0` and sends `i + 1`
to `ρ i + 1`. -/
def liftRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ρ i + 1

/-- **Renaming.** The expression obtained by replacing each free variable `i` by `ρ i`, lifting
`ρ` under each binder (once under `lam`, twice under `fix`). -/
def rename (ρ : ℕ → ℕ) : Expr → Expr
  | fail => fail
  | unit => unit
  | tt => tt
  | ff => ff
  | lam M => lam (rename (liftRen ρ) M)
  | var i => var (ρ i)
  | app M₁ M₂ => app (rename ρ M₁) (rename ρ M₂)
  | fix M => fix (rename (liftRen (liftRen ρ)) M)
  | ite M₀ M₁ M₂ => ite (rename ρ M₀) (rename ρ M₁) (rename ρ M₂)

/-- Lifting of a substitution under one binder: it sends `0` to `var 0` and `i + 1` to `σ i`
with its free variables shifted up by one. -/
def liftSub (σ : ℕ → Expr) : ℕ → Expr
  | 0 => var 0
  | i + 1 => rename Nat.succ (σ i)

/-- **Parallel substitution.** The capture-avoiding substitution replacing each free variable `i`
by `σ i`, lifting `σ` under each binder (once under `lam`, twice under `fix`). -/
def subst (σ : ℕ → Expr) : Expr → Expr
  | fail => fail
  | unit => unit
  | tt => tt
  | ff => ff
  | lam M => lam (subst (liftSub σ) M)
  | var i => σ i
  | app M₁ M₂ => app (subst σ M₁) (subst σ M₂)
  | fix M => fix (subst (liftSub (liftSub σ)) M)
  | ite M₀ M₁ M₂ => ite (subst σ M₀) (subst σ M₁) (subst σ M₂)

/-- The substitution of `N` for the variable `0` that removes that binder: it sends `0` to `N` and
`i + 1` to `var i`. So `subst (single V) M` is $[V/x]M$ for the body `M` of $\lambda x.M$. -/
def single (N : Expr) : ℕ → Expr
  | 0 => N
  | i + 1 => var i

end Expr

/-- **Typing of Boolean PCF.** `HasType Γ M τ` is the judgement $\Gamma \vdash M : \tau$ of the
standard simple typing, where the context $\Gamma$ lists the types of de Bruijn indices `0, 1, …`:
$\mathbf{fail}$ has every type; $()$ has type $\mathbf{unit}$; $\mathbf{true}$ and
$\mathbf{false}$ have type $\mathbf{bool}$; a variable has its type in $\Gamma$; $\lambda x.M$ has
type $\tau_1 \to \tau_2$ if $\Gamma, x : \tau_1 \vdash M : \tau_2$; $M_1\,M_2$ has type $\tau$ if
$M_1 : \tau_2 \to \tau$ and $M_2 : \tau_2$; $\mathbf{fix}(f, x, M)$ has type
$\tau_1 \to \tau_2$ if $\Gamma, f : \tau_1 \to \tau_2, x : \tau_1 \vdash M : \tau_2$; and
$\mathbf{if}\ M_0\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$ has type $\tau$ if
$M_0 : \mathbf{bool}$, $M_1 : \tau$ and $M_2 : \tau$. -/
inductive HasType : List Ty → Expr → Ty → Prop where
  | fail {Γ : List Ty} {τ : Ty} : HasType Γ .fail τ
  | unit {Γ : List Ty} : HasType Γ .unit Ty.unit
  | tt {Γ : List Ty} : HasType Γ .tt Ty.bool
  | ff {Γ : List Ty} : HasType Γ .ff Ty.bool
  | var {Γ : List Ty} {i : ℕ} {τ : Ty} : Γ[i]? = some τ → HasType Γ (.var i) τ
  | lam {Γ : List Ty} {M : Expr} {τ₁ τ₂ : Ty} :
      HasType (τ₁ :: Γ) M τ₂ → HasType Γ (.lam M) (τ₁ ⇒ τ₂)
  | app {Γ : List Ty} {M₁ M₂ : Expr} {τ₂ τ : Ty} :
      HasType Γ M₁ (τ₂ ⇒ τ) → HasType Γ M₂ τ₂ → HasType Γ (.app M₁ M₂) τ
  | fix {Γ : List Ty} {M : Expr} {τ₁ τ₂ : Ty} :
      HasType (τ₁ :: (τ₁ ⇒ τ₂) :: Γ) M τ₂ → HasType Γ (.fix M) (τ₁ ⇒ τ₂)
  | ite {Γ : List Ty} {M₀ M₁ M₂ : Expr} {τ : Ty} :
      HasType Γ M₀ Ty.bool → HasType Γ M₁ τ → HasType Γ M₂ τ → HasType Γ (.ite M₀ M₁ M₂) τ

/-- **Evaluation contexts.** The call-by-value evaluation contexts
$E ::= [\,] \mid E\,M \mid V\,E \mid \mathbf{if}\ E\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$; in
$V\,E$ the left component is a value. -/
inductive ECtx where
  /-- The hole $[\,]$. -/
  | hole
  /-- The context $E\,M$. -/
  | appL (E : ECtx) (M : Expr)
  /-- The context $V\,E$, for a value $V$. -/
  | appR (V : Expr) (hV : V.IsValue) (E : ECtx)
  /-- The context $\mathbf{if}\ E\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$. -/
  | ite (E : ECtx) (M₁ M₂ : Expr)

/-- The expression $E[M]$ obtained by filling the hole of the evaluation context $E$ with $M$. -/
def ECtx.fill : ECtx → Expr → Expr
  | hole, M => M
  | appL E N, M => .app (E.fill M) N
  | appR V _ E, M => .app V (E.fill M)
  | ite E M₁ M₂, M => .ite (E.fill M) M₁ M₂

/-- **Head reductions of Boolean PCF.** $(\lambda x.M)\,V \to [V/x]M$ for a value $V$;
$\mathbf{if}\ \mathbf{true}\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2 \to M_1$;
$\mathbf{if}\ \mathbf{false}\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2 \to M_2$; and
$\mathbf{fix}(f, x, M) \to \lambda x.[\mathbf{fix}(f, x, M)/f]M$. -/
inductive HeadStep : Expr → Expr → Prop where
  | beta {M V : Expr} : V.IsValue → HeadStep (.app (.lam M) V) (M.subst (Expr.single V))
  | iteTrue {M₁ M₂ : Expr} : HeadStep (.ite .tt M₁ M₂) M₁
  | iteFalse {M₁ M₂ : Expr} : HeadStep (.ite .ff M₁ M₂) M₂
  | fix {M : Expr} :
      HeadStep (.fix M) (.lam (M.subst (Expr.liftSub (Expr.single (.fix M)))))

/-- **Call-by-value reduction of Boolean PCF.** $M \longrightarrow N$ holds when
$M = E[M']$ and $N = E[N']$ for an evaluation context $E$ and a head reduction $M' \to N'$, or
when $M = E[\mathbf{fail}]$ and $N = \mathbf{fail}$. -/
inductive Step : Expr → Expr → Prop where
  | ctx (E : ECtx) {M N : Expr} : HeadStep M N → Step (E.fill M) (E.fill N)
  | fail (E : ECtx) : Step (E.fill .fail) .fail

/-- **Multi-step reduction.** $M \longrightarrow^* N$, the reflexive transitive closure of
`Step`. -/
def Steps : Expr → Expr → Prop := Relation.ReflTransGen Step

/-- **Programs of Boolean PCF.** A program is a closed expression $M$ with $\vdash M : b$ for a
base type $b$, that is, typed in the empty context. -/
def IsProgram (M : Expr) : Prop := ∃ b : BaseTy, HasType [] M (.base b)

/-- **The reachability problem for Boolean PCF.** Given a closed expression $M$ with
$\vdash M : b$ for a base type $b$ (`IsProgram`), decide whether
$M \longrightarrow^* \mathbf{fail}$ (`Steps`). As a decision problem its instances are the
programs, and its set of yes-instances is the set of programs $M$ with
$M \longrightarrow^* \mathbf{fail}$. Here Boolean PCF is the call-by-value simply typed λ-calculus
over $\mathbf{unit}$ and $\mathbf{bool}$ with $\mathbf{fix}$, conditionals and $\mathbf{fail}$ of
`Expr`, `HasType` and `Step` (Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed
Lambda Calculus*, POPL 2025, arXiv:2411.06086v2, Section 2.1 and Definition 2.1). This definition
specifies the yes-instances; it does not supply a decision procedure. -/
def reachabilityProblem :
    {P : Set {M : Expr // IsProgram M} //
      ∀ M : {M : Expr // IsProgram M}, M ∈ P ↔ Steps M.val .fail} :=
  ⟨{M | Steps M.val .fail}, fun _ => Iff.rfl⟩

end Cslib.Languages.LambdaCalculus.BooleanPCF
