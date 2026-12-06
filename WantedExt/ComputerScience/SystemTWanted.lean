/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax

/-!
# Gödel's System T

The constant presentation of System T, with the predecessor before the recursive result
in the step function of the recursor.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemT.ConstantPresentation

open scoped CslibStlc

/-- Terms of System T over the single base type `Stlc.Ty.base ()`, representing `nat`.
The successor and each recursor are constants, so partial applications are terms. -/
inductive Tm : List (Stlc.Ty Unit) → Stlc.Ty Unit → Type where
  | var {Γ : List (Stlc.Ty Unit)} {A : Stlc.Ty Unit} : Stlc.Var Γ A → Tm Γ A
  | app {Γ : List (Stlc.Ty Unit)} {A B : Stlc.Ty Unit} :
      Tm Γ (A ⇒ B) → Tm Γ A → Tm Γ B
  | lam {Γ : List (Stlc.Ty Unit)} {A B : Stlc.Ty Unit} :
      Tm (A :: Γ) B → Tm Γ (A ⇒ B)
  | zero {Γ : List (Stlc.Ty Unit)} : Tm Γ (.base ())
  | succ {Γ : List (Stlc.Ty Unit)} : Tm Γ (.base () ⇒ .base ())
  | recursor {Γ : List (Stlc.Ty Unit)} {A : Stlc.Ty Unit} :
      Tm Γ (A ⇒ (.base () ⇒ A ⇒ A) ⇒ .base () ⇒ A)

namespace Tm

/-- Rename free variables, lifting the renaming beneath each lambda binder. -/
def rename : {Γ Δ : List (Stlc.Ty Unit)} → Stlc.Ren Γ Δ →
    {A : Stlc.Ty Unit} → Tm Γ A → Tm Δ A
  | _, _, ρ, _, .var x => .var (ρ x)
  | _, _, ρ, _, .app f a => .app (rename ρ f) (rename ρ a)
  | _, _, ρ, _, .lam b => .lam (rename (Stlc.Var.lift ρ) b)
  | _, _, _, _, .zero => .zero
  | _, _, _, _, .succ => .succ
  | _, _, _, _, .recursor => .recursor

/-- Lift a simultaneous substitution beneath a lambda binder. -/
def liftSub {Γ Δ : List (Stlc.Ty Unit)} {A : Stlc.Ty Unit}
    (σ : ∀ {B : Stlc.Ty Unit}, Stlc.Var Γ B → Tm Δ B) :
    ∀ {B : Stlc.Ty Unit}, Stlc.Var (A :: Γ) B → Tm (A :: Δ) B
  | _, .zero => .var .zero
  | _, .succ x => rename Stlc.Var.succ (σ x)

/-- Capture-avoiding simultaneous substitution of System T terms. -/
def subst : {Γ Δ : List (Stlc.Ty Unit)} →
    (∀ {B : Stlc.Ty Unit}, Stlc.Var Γ B → Tm Δ B) →
    {A : Stlc.Ty Unit} → Tm Γ A → Tm Δ A
  | _, _, σ, _, .var x => σ x
  | _, _, σ, _, .app f a => .app (subst σ f) (subst σ a)
  | _, _, σ, _, .lam b => .lam (subst (liftSub σ) b)
  | _, _, _, _, .zero => .zero
  | _, _, _, _, .succ => .succ
  | _, _, _, _, .recursor => .recursor

/-- Substitute an argument for the newest variable of a lambda body. -/
def instantiate {Γ : List (Stlc.Ty Unit)} {A B : Stlc.Ty Unit}
    (b : Tm (A :: Γ) B) (a : Tm Γ A) : Tm Γ B :=
  subst (fun {C} (x : Stlc.Var (A :: Γ) C) =>
    match x with
    | .zero => a
    | .succ y => .var y) b

end Tm

/-- Closure under the three generating reductions and all term contexts. -/
def IsReduction
    (r : ∀ {Γ : List (Stlc.Ty Unit)} {A : Stlc.Ty Unit}, Tm Γ A → Tm Γ A → Prop) : Prop :=
  (∀ (Γ : List (Stlc.Ty Unit)) (A B : Stlc.Ty Unit)
      (b : Tm (A :: Γ) B) (a : Tm Γ A),
    r (.app (.lam b) a) (b.instantiate a)) ∧
  (∀ (Γ : List (Stlc.Ty Unit)) (A : Stlc.Ty Unit)
      (u : Tm Γ A) (v : Tm Γ (.base () ⇒ A ⇒ A)),
    r (.app (.app (.app .recursor u) v) .zero) u) ∧
  (∀ (Γ : List (Stlc.Ty Unit)) (A : Stlc.Ty Unit)
      (u : Tm Γ A) (v : Tm Γ (.base () ⇒ A ⇒ A)) (t : Tm Γ (.base ())),
    r (.app (.app (.app .recursor u) v) (.app .succ t))
      (.app (.app v t) (.app (.app (.app .recursor u) v) t))) ∧
  (∀ (Γ : List (Stlc.Ty Unit)) (A B : Stlc.Ty Unit)
      (f f' : Tm Γ (A ⇒ B)) (a : Tm Γ A),
    r f f' → r (.app f a) (.app f' a)) ∧
  (∀ (Γ : List (Stlc.Ty Unit)) (A B : Stlc.Ty Unit)
      (f : Tm Γ (A ⇒ B)) (a a' : Tm Γ A),
    r a a' → r (.app f a) (.app f a')) ∧
  (∀ (Γ : List (Stlc.Ty Unit)) (A B : Stlc.Ty Unit)
      (b b' : Tm (A :: Γ) B),
    r b b' → r (.lam b) (.lam b'))

/-- **Gödel's System T.** Its simple types are `Stlc.Ty Unit`, with the sole base type
`Stlc.Ty.base ()` representing `nat`. Its terms are exactly `Tm`: typed de Bruijn variables,
applications, abstractions, and the constants `0 : nat`, `S : nat → nat`, and, for every
simple type `A`, `R_A : A → (nat → A → A) → nat → A`.

The missing data is the least relation on these terms closed under beta reduction,
`R u v 0 → u`, and `R u v (S t) → v t (R u v t)`, and under application and abstraction.
Thus reduction is full and includes no additional steps. The step function takes the
predecessor before the recursive result, as in the constant presentation stated here.

Source: J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press,
1989, Chapter 7. -/
def_wanted systemT :
    {r : ∀ {Γ : List (Stlc.Ty Unit)} {A : Stlc.Ty Unit}, Tm Γ A → Tm Γ A → Prop //
      IsReduction r ∧
      ∀ s : ∀ {Γ : List (Stlc.Ty Unit)} {A : Stlc.Ty Unit}, Tm Γ A → Tm Γ A → Prop,
        IsReduction s →
        ∀ (Γ : List (Stlc.Ty Unit)) (A : Stlc.Ty Unit) (t u : Tm Γ A), r t u → s t u}

end Cslib.Languages.LambdaCalculus.SystemT.ConstantPresentation
