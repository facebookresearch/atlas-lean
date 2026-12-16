/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax

public section

namespace Cslib.Languages.LambdaCalculus.Stlc.Bidirectional

/-- Raw terms with de Bruijn variables, unit, unannotated abstractions, applications, and
ascriptions. Ascription types are built from the unit type and arrows. -/
inductive Expr where
  | var : Nat → Expr
  | unit : Expr
  | lam : Expr → Expr
  | app : Expr → Expr → Expr
  | ascribe : Expr → Ty Unit → Expr

/-- A bidirectional typing system: a checking relation `Γ ⊢ e ⇐ B` and a synthesis relation
`Γ ⊢ e ⇒ B` on a context `Γ`, a raw term `e` and a type `B`, satisfying exactly these rules.
A variable synthesizes its context type; an ascription `(e : A)` synthesizes `A` when `e` checks
against `A`; an application `f u` synthesizes `B` when `f` synthesizes `A → B` and `u` checks
against `A`. Unit checks against the unit type; an abstraction `λ. e` checks against `A → C`
when `e` checks against `C` in the context extended by `A`; and a term checks against `B` when it
synthesizes `B`. No other judgment holds: in particular unit and abstractions never synthesize.
Contexts list the types of distinct de Bruijn variables; index zero denotes the most recently
bound variable. Extending by `A :: Γ` introduces a fresh binder and shifts outer indices,
representing named terms up to renaming of bound variables. -/
structure TypingSystem where
  check : List (Ty Unit) → Expr → Ty Unit → Prop
  synth : List (Ty Unit) → Expr → Ty Unit → Prop
  synth_iff : ∀ (Γ : List (Ty Unit)) (e : Expr) (B : Ty Unit),
    synth Γ e B ↔ match e with
      | .var x => Γ[x]? = some B
      | .unit => False
      | .lam _ => False
      | .app f u => ∃ A : Ty Unit, synth Γ f (.arr A B) ∧ check Γ u A
      | .ascribe e A => check Γ e A ∧ A = B
  check_iff : ∀ (Γ : List (Ty Unit)) (e : Expr) (B : Ty Unit),
    check Γ e B ↔
      (match e, B with
        | .unit, .base () => True
        | .lam body, .arr A C => check (A :: Γ) body C
        | _, _ => False) ∨
      ∃ A : Ty Unit, synth Γ e A ∧ A = B

/-- **Bidirectional typing for unit and arrows.** Provide checking and synthesis judgments for
`Ty Unit` and the raw terms `Expr`, with exactly these simultaneous rules: variables synthesize
their context type; an ascription synthesizes its annotation when its term checks against it;
application synthesizes the codomain of a synthesized arrow whose domain its argument checks;
unit checks against the unit type; an unannotated abstraction checks against an arrow when its
body checks against the codomain in the domain-extended context; and synthesis allows checking
at a syntactically equal type. The two complete characterizations exclude all other rules,
including synthesis for unit and unannotated abstractions. Context extension uses de Bruijn
indices to implement the fresh-bound-variable convention.

Source: J. Dunfield and N. Krishnaswami, “Bidirectional Typing”, ACM Computing Surveys 54(5),
article 98, §2, Figure 1 (author version: https://arxiv.org/abs/1908.05839v2). -/
def_wanted bidirectionalTyping_unitAndArrows : TypingSystem

end Cslib.Languages.LambdaCalculus.Stlc.Bidirectional
