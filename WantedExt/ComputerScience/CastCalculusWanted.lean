/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.GradualTyping.Typing
public import Mathlib.Logic.Relation

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.GradualTyping.CastCalculus

open scoped Cslib.Languages.LambdaCalculus.GradualTyping

/-- Ground types are the base types and the arrow from unknown to unknown. -/
inductive IsGround : GTy → Prop
  | base (b : BaseTy) : IsGround (.base (some b))
  | arr : IsGround (.arr ⋆ ⋆)

/-- Scope-correct expressions of the internal cast calculus. -/
inductive Expr (Prim : BaseTy → BaseTy → Type) : Nat → Type
  | const {n : Nat} {A : GTy} : Const Prim A → Expr Prim n
  | var {n : Nat} : Fin n → Expr Prim n
  | lam {n : Nat} (A : GTy) : Expr Prim (n + 1) → Expr Prim n
  | app {n : Nat} : Expr Prim n → Expr Prim n → Expr Prim n
  | cast {n : Nat} : Expr Prim n → GTy → GTy → Nat → Expr Prim n
  | blame {n : Nat} : GTy → Nat → Expr Prim n

/-- Lift a renaming past the newest de Bruijn variable. -/
def liftRen {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i ↦ (ρ i).succ)

/-- Rename free variables, lifting the renaming under abstractions. -/
def Expr.rename {Prim : BaseTy → BaseTy → Type} {n m : Nat}
    (ρ : Fin n → Fin m) : Expr Prim n → Expr Prim m
  | .const k => .const k
  | .var i => .var (ρ i)
  | .lam A body => .lam A (body.rename (liftRen ρ))
  | .app f a => .app (f.rename ρ) (a.rename ρ)
  | .cast f A B label => .cast (f.rename ρ) A B label
  | .blame A label => .blame A label

/-- Lift a simultaneous substitution under a binder, weakening its images. -/
def liftSub {Prim : BaseTy → BaseTy → Type} {n m : Nat}
    (σ : Fin n → Expr Prim m) : Fin (n + 1) → Expr Prim (m + 1) :=
  Fin.cases (.var 0) (fun i ↦ (σ i).rename Fin.succ)

/-- Capture-avoiding simultaneous substitution. -/
def Expr.subst {Prim : BaseTy → BaseTy → Type} {n m : Nat}
    (σ : Fin n → Expr Prim m) : Expr Prim n → Expr Prim m
  | .const k => .const k
  | .var i => σ i
  | .lam A body => .lam A (body.subst (liftSub σ))
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .cast f A B label => .cast (f.subst σ) A B label
  | .blame A label => .blame A label

/-- Substitute the argument for the newest variable in an abstraction's body. -/
def Expr.instantiate {Prim : BaseTy → BaseTy → Type} {n : Nat}
    (body : Expr Prim (n + 1)) (v : Expr Prim n) : Expr Prim n :=
  body.subst (Fin.cases v Expr.var)

/-- A predicate on cast expressions in any scope. -/
abbrev ValueRelation (Prim : BaseTy → BaseTy → Type) :=
  {n : Nat} → Expr Prim n → Prop

/-- Target typing relative to a gradual context. -/
abbrev TypingRelation (Prim : BaseTy → BaseTy → Type) :=
  (Γ : List GTy) → Expr Prim Γ.length → GTy → Prop

/-- Translation from the existing gradual source syntax. -/
abbrev InsertionRelation (Prim : BaseTy → BaseTy → Type) :=
  (Γ : List GTy) → Tm Prim Γ.length → Expr Prim Γ.length → GTy → Prop

/-- One-step target reduction in a context. -/
abbrev StepRelation (Prim : BaseTy → BaseTy → Type) :=
  (Γ : List GTy) → Expr Prim Γ.length → Expr Prim Γ.length → Prop

/-- One layer of the value grammar; recursive premises use the supplied predicate. -/
inductive ValueRules {Prim : BaseTy → BaseTy → Type} (V : ValueRelation Prim) :
    {n : Nat} → Expr Prim n → Prop
  | const {n : Nat} {A : GTy} (k : Const Prim A) : ValueRules V (.const (n := n) k)
  | lam {n : Nat} (A : GTy) (body : Expr Prim (n + 1)) : ValueRules V (.lam A body)
  | function {n : Nat} {v : Expr Prim n} {A B C D : GTy} (label : Nat)
      (hv : V v) : ValueRules V (.cast v (.arr A B) (.arr C D) label)
  | injection {n : Nat} {v : Expr Prim n} {G : GTy} (label : Nat)
      (hv : V v) (hG : IsGround G) : ValueRules V (.cast v G ⋆ label)

/-- One layer of target typing, including explicit consistent casts and typed blame. -/
inductive TypingRules {Prim : BaseTy → BaseTy → Type} (H : TypingRelation Prim) :
    (Γ : List GTy) → Expr Prim Γ.length → GTy → Prop
  | const {Γ : List GTy} {A : GTy} (k : Const Prim A) : TypingRules H Γ (.const k) A
  | var {Γ : List GTy} (i : Fin Γ.length) : TypingRules H Γ (.var i) Γ[i]
  | lam {Γ : List GTy} {A B : GTy} {body : Expr Prim (Γ.length + 1)}
      (hbody : H (A :: Γ) body B) : TypingRules H Γ (.lam A body) (.arr A B)
  | app {Γ : List GTy} {f a : Expr Prim Γ.length} {A B : GTy}
      (hf : H Γ f (.arr A B)) (ha : H Γ a A) : TypingRules H Γ (.app f a) B
  | cast {Γ : List GTy} {f : Expr Prim Γ.length} {A B : GTy} (label : Nat)
      (hf : H Γ f A) (hc : Consistent A B) : TypingRules H Γ (.cast f A B label) B
  | blame {Γ : List GTy} (A : GTy) (label : Nat) : TypingRules H Γ (.blame A label) A

/-- One layer of cast insertion; source typing supplies the label-uniqueness condition. -/
inductive InsertionRules {Prim : BaseTy → BaseTy → Type} (I : InsertionRelation Prim) :
    (Γ : List GTy) → Tm Prim Γ.length → Expr Prim Γ.length → GTy → Prop
  | const {Γ : List GTy} {A : GTy} (k : Const Prim A) :
      InsertionRules I Γ (.const k) (.const k) A
  | var {Γ : List GTy} (i : Fin Γ.length) :
      InsertionRules I Γ (.var i) (.var i) Γ[i]
  | lam {Γ : List GTy} {A B : GTy} {body : Tm Prim (Γ.length + 1)}
      {f : Expr Prim (Γ.length + 1)} (hbody : I (A :: Γ) body f B) :
      InsertionRules I Γ (.lam A body) (.lam A f) (.arr A B)
  | app {Γ : List GTy} {e₁ e₂ : Tm Prim Γ.length} {f₁ f₂ : Expr Prim Γ.length}
      {F B C D : GTy} (label : Nat) (hf : I Γ e₁ f₁ F) (ha : I Γ e₂ f₂ B)
      (hm : funMatch F = some (C, D)) (hc : Consistent B C) :
      InsertionRules I Γ (.app label e₁ e₂)
        (.app (.cast f₁ F (.arr C D) label) (.cast f₂ B C label)) D

/-- A single call-by-value evaluation frame; no frame descends under a lambda. -/
inductive Frame (Prim : BaseTy → BaseTy → Type) (n : Nat)
  | appLeft : Expr Prim n → Frame Prim n
  | appRight : Expr Prim n → Frame Prim n
  | cast : GTy → GTy → Nat → Frame Prim n

/-- Fill the expression hole of an evaluation frame. -/
def Frame.fill {Prim : BaseTy → BaseTy → Type} {n : Nat}
    (E : Frame Prim n) (f : Expr Prim n) : Expr Prim n :=
  match E with
  | .appLeft a => .app f a
  | .appRight v => .app v f
  | .cast A B label => .cast f A B label

/-- The argument frame is enabled only after the function is a value. -/
def Frame.Allowed {Prim : BaseTy → BaseTy → Type} {n : Nat}
    (V : ValueRelation Prim) : Frame Prim n → Prop
  | .appRight v => V v
  | .appLeft _ | .cast _ _ _ => True

/-- The input and output types of a frame, used to reannotate propagated blame. -/
inductive FrameTyping {Prim : BaseTy → BaseTy → Type} (H : TypingRelation Prim)
    (Γ : List GTy) : Frame Prim Γ.length → GTy → GTy → Prop
  | appLeft {a : Expr Prim Γ.length} {A B : GTy} (ha : H Γ a A) :
      FrameTyping H Γ (.appLeft a) (.arr A B) B
  | appRight {f : Expr Prim Γ.length} {A B : GTy} (hf : H Γ f (.arr A B)) :
      FrameTyping H Γ (.appRight f) A B
  | cast {A B : GTy} (label : Nat) (hc : Consistent A B) :
      FrameTyping H Γ (.cast A B label) A B

/-- Head reductions, including the total interpretation of primitive constants. -/
inductive HeadStep {Prim : BaseTy → BaseTy → Type} (sig : ConstSignature Prim)
    (V : ValueRelation Prim) (H : TypingRelation Prim) (Γ : List GTy) :
    Expr Prim Γ.length → Expr Prim Γ.length → Prop
  | beta {A : GTy} {body : Expr Prim (Γ.length + 1)} {v : Expr Prim Γ.length}
      (hv : V v) : HeadStep sig V H Γ (.app (.lam A body) v) (body.instantiate v)
  | prim {A B : BaseTy} (k : Prim A B) (a : Literal A) :
      HeadStep sig V H Γ (.app (.const (.prim k)) (.const (.literal a)))
        (.const (.literal (sig.eval k a)))
  | idBase {v : Expr Prim Γ.length} (b : BaseTy) (label : Nat) (hv : V v) :
      HeadStep sig V H Γ (.cast v (.base (some b)) (.base (some b)) label) v
  | idStar {v : Expr Prim Γ.length} (label : Nat) (hv : V v) :
      HeadStep sig V H Γ (.cast v ⋆ ⋆ label) v
  | succeed {v : Expr Prim Γ.length} {G : GTy} (l₁ l₂ : Nat)
      (hv : V v) (hG : IsGround G) :
      HeadStep sig V H Γ (.cast (.cast v G ⋆ l₁) ⋆ G l₂) v
  | fail {v : Expr Prim Γ.length} {G₁ G₂ : GTy} (l₁ l₂ : Nat)
      (hv : V v) (hG₁ : IsGround G₁) (hG₂ : IsGround G₂) (hne : G₁ ≠ G₂) :
      HeadStep sig V H Γ (.cast (.cast v G₁ ⋆ l₁) ⋆ G₂ l₂) (.blame G₂ l₂)
  | appCast {v₁ v₂ : Expr Prim Γ.length} {A B C D : GTy} (label : Nat)
      (hv₁ : V v₁) (hv₂ : V v₂) :
      HeadStep sig V H Γ (.app (.cast v₁ (.arr A B) (.arr C D) label) v₂)
        (.cast (.app v₁ (.cast v₂ C A label)) B D label)
  | ground {v : Expr Prim Γ.length} {T G : GTy} (label : Nat)
      (hv : V v) (hT : T ≠ ⋆) (hne : T ≠ G) (hG : IsGround G)
      (hc : Consistent T G) :
      HeadStep sig V H Γ (.cast v T ⋆ label) (.cast (.cast v T G label) G ⋆ label)
  | expand {v : Expr Prim Γ.length} {T G : GTy} (label : Nat)
      (hv : V v) (hT : T ≠ ⋆) (hne : T ≠ G) (hG : IsGround G)
      (hc : Consistent T G) :
      HeadStep sig V H Γ (.cast v ⋆ T label) (.cast (.cast v ⋆ G label) G T label)
  | blame {E : Frame Prim Γ.length} {A B : GTy} (label : Nat)
      (hE : E.Allowed V) (ht : FrameTyping H Γ E A B) :
      HeadStep sig V H Γ (E.fill (.blame A label)) (.blame B label)

/-- One layer of reduction: a head rule or reduction in an enabled evaluation frame. -/
inductive StepRules {Prim : BaseTy → BaseTy → Type} (sig : ConstSignature Prim)
    (V : ValueRelation Prim) (H : TypingRelation Prim) (S : StepRelation Prim)
    (Γ : List GTy) : Expr Prim Γ.length → Expr Prim Γ.length → Prop
  | head {f f' : Expr Prim Γ.length} (h : HeadStep sig V H Γ f f') :
      StepRules sig V H S Γ f f'
  | cong {E : Frame Prim Γ.length} {f f' : Expr Prim Γ.length}
      (hE : E.Allowed V) (h : S Γ f f') :
      StepRules sig V H S Γ (E.fill f) (E.fill f')

/-- Semantic data specified by the cast calculus and its source evaluation judgments. -/
structure Specification {Prim : BaseTy → BaseTy → Type} (sig : ConstSignature Prim) where
  value : ValueRelation Prim
  value_iff : ∀ {n : Nat} (v : Expr Prim n), value v ↔ ValueRules value v
  result : ValueRelation Prim
  result_iff : ∀ {n : Nat} (r : Expr Prim n),
    result r ↔ value r ∨ ∃ (A : GTy) (label : Nat), r = .blame A label
  typing : TypingRelation Prim
  typing_iff : ∀ (Γ : List GTy) (f : Expr Prim Γ.length) (A : GTy),
    typing Γ f A ↔ TypingRules typing Γ f A
  insertion : InsertionRelation Prim
  insertion_iff : ∀ (Γ : List GTy) (e : Tm Prim Γ.length) (f : Expr Prim Γ.length) (A : GTy),
    insertion Γ e f A ↔ HasType sig Γ e A ∧ InsertionRules insertion Γ e f A
  step : StepRelation Prim
  step_iff : ∀ (Γ : List GTy) (f f' : Expr Prim Γ.length),
    step Γ f f' ↔ StepRules sig value typing step Γ f f'
  evaluates : Tm Prim 0 → Expr Prim 0 → Prop
  evaluates_iff : ∀ (e : Tm Prim 0) (r : Expr Prim 0), evaluates e r ↔
    ∃ (A : GTy) (f : Expr Prim 0),
      insertion [] e f A ∧ Relation.ReflTransGen (step []) f r ∧ result r
  diverges : Tm Prim 0 → Prop
  diverges_iff : ∀ (e : Tm Prim 0), diverges e ↔
    ∃ (A : GTy) (f : Expr Prim 0), insertion [] e f A ∧
      ∃ trace : Nat → Expr Prim 0, trace 0 = f ∧ ∀ i : Nat, step [] (trace i) (trace (i + 1))

/-- **The cast calculus and cast insertion.** For any family of base-to-base primitive
constants with a total interpretation, construct the internal calculus's values, results,
typing, cast insertion, call-by-value reduction, and closed-source evaluation and divergence.
The equivalences specify exactly the rules: recursive premises inspect strict subexpressions,
so they exclude additional typing, insertion, value, or reduction derivations. Blame retains
its label and is reannotated at the output type of its evaluation frame. Source typing is the
existing GTLC judgment, including its uniqueness requirement for application labels.

Source: Siek, Vitousek, Cimini, and Boyland, *Refined Criteria for Gradual Typing*, SNAPL 2015,
§3, Figures 3–4, https://doi.org/10.4230/LIPIcs.SNAPL.2015.274.
The primitive-application rule uses the signature's total interpretation; it supplements
Figure 4's rules for the function constants exemplified by `inc` in §4.1. Divergence means an
infinite reduction sequence, not failure to reach a result through a stuck expression. -/
def_wanted castCalculus {Prim : BaseTy → BaseTy → Type} (sig : ConstSignature Prim) :
  Specification sig

end Cslib.Languages.LambdaCalculus.GradualTyping.CastCalculus
