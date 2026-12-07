/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Substitution
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Basic

public section

namespace Cslib.Languages.LambdaCalculus.StlcExtended.CurryHoward

universe u

/-- The atomic, conjunction and implication types. -/
def IsType {Atom : Type u} : Ty Atom → Prop
  | .base _ => True
  | .arr A B | .prod A B => IsType A ∧ IsType B
  | _ => False

/-- Terms using only variables, abstraction, application, pairing and projections. -/
def IsTerm {Atom : Type u} : {Γ : List (Ty Atom)} → {A : Ty Atom} → Tm Γ A → Prop
  | _, A, .var _ => IsType A
  | _, _, .lam (A := A) body => IsType A ∧ IsTerm body
  | _, _, .app f a | _, _, .pair f a => IsTerm f ∧ IsTerm a
  | _, _, .fst p | _, _, .snd p => IsTerm p
  | _, _, _ => False

/-- Intrinsically typed terms in the conjunction–implication fragment. -/
abbrev Term {Atom : Type u} (Γ : List (Ty Atom)) (A : Ty Atom) :=
  {t : Tm Γ A // IsTerm t}

/-- Natural-deduction trees. A context position identifies a parcel, even when two
positions carry the same formula. Implication introduction discharges position zero;
older positions shift under the binder. Bound parcel names use de Bruijn notation. -/
inductive Deduction {Atom : Type u} : List (Ty Atom) → Ty Atom → Type u where
  | hyp {Γ : List (Ty Atom)} {A : Ty Atom} : IsType A → Var Γ A → Deduction Γ A
  | andI {Γ : List (Ty Atom)} {A B : Ty Atom} :
      Deduction Γ A → Deduction Γ B → Deduction Γ (.prod A B)
  | andEL {Γ : List (Ty Atom)} {A B : Ty Atom} : Deduction Γ (.prod A B) → Deduction Γ A
  | andER {Γ : List (Ty Atom)} {A B : Ty Atom} : Deduction Γ (.prod A B) → Deduction Γ B
  | impI {Γ : List (Ty Atom)} {A B : Ty Atom} :
      IsType A → Deduction (A :: Γ) B → Deduction Γ (.arr A B)
  | impE {Γ : List (Ty Atom)} {A B : Ty Atom} :
      Deduction Γ (.arr A B) → Deduction Γ A → Deduction Γ B

namespace Deduction

/-- Renaming parcels, lifting the renaming under implication introduction. -/
def rename {Atom : Type u} : {Γ Δ : List (Ty Atom)} → Ren Γ Δ →
    {A : Ty Atom} → Deduction Γ A → Deduction Δ A
  | _, _, ρ, _, .hyp h x => .hyp h (ρ x)
  | _, _, ρ, _, .andI d e => .andI (rename ρ d) (rename ρ e)
  | _, _, ρ, _, .andEL d => .andEL (rename ρ d)
  | _, _, ρ, _, .andER d => .andER (rename ρ d)
  | _, _, ρ, _, .impI h d => .impI h (rename (Var.lift ρ) d)
  | _, _, ρ, _, .impE d e => .impE (rename ρ d) (rename ρ e)

/-- A simultaneous grafting assigns a deduction to each fragment parcel. -/
abbrev Graft {Atom : Type u} (Γ Δ : List (Ty Atom)) :=
  ∀ {A : Ty Atom}, IsType A → Var Γ A → Deduction Δ A

/-- Lifting grafting avoids capture by the newly discharged parcel. -/
def lift {Atom : Type u} {Γ Δ : List (Ty Atom)} {A : Ty Atom}
    (hA : IsType A) (σ : Graft Γ Δ) : Graft (A :: Γ) (A :: Δ)
  | _, _, .zero => .hyp hA .zero
  | _, h, .succ x => rename .succ (σ h x)

/-- Replace hypothesis leaves by deductions, lifting under discharge. -/
def graft {Atom : Type u} : {Γ Δ : List (Ty Atom)} → Graft Γ Δ →
    {A : Ty Atom} → Deduction Γ A → Deduction Δ A
  | _, _, σ, _, .hyp h x => σ h x
  | _, _, σ, _, .andI d e => .andI (graft σ d) (graft σ e)
  | _, _, σ, _, .andEL d => .andEL (graft σ d)
  | _, _, σ, _, .andER d => .andER (graft σ d)
  | _, _, σ, _, .impI h d => .impI h (graft (lift h σ) d)
  | _, _, σ, _, .impE d e => .impE (graft σ d) (graft σ e)

/-- Substitute a deduction for all leaves in the discharged parcel. -/
def instantiate {Atom : Type u} {Γ : List (Ty Atom)} {A B : Ty Atom}
    (body : Deduction (A :: Γ) B) (a : Deduction Γ A) : Deduction Γ B :=
  graft (fun {C} h (x : Var (A :: Γ) C) => match x with
    | .zero => a
    | .succ y => .hyp h y) body

/-- Full introduction–elimination detour reduction, in every premise and under discharge. -/
inductive Step {Atom : Type u} : {Γ : List (Ty Atom)} → {A : Ty Atom} →
    Deduction Γ A → Deduction Γ A → Prop where
  | beta {Γ : List (Ty Atom)} {A B : Ty Atom} (h : IsType A)
      (body : Deduction (A :: Γ) B) (a : Deduction Γ A) :
      Step (.impE (.impI h body) a) (instantiate body a)
  | fstPair {Γ : List (Ty Atom)} {A B : Ty Atom}
      (d : Deduction Γ A) (e : Deduction Γ B) : Step (.andEL (.andI d e)) d
  | sndPair {Γ : List (Ty Atom)} {A B : Ty Atom}
      (d : Deduction Γ A) (e : Deduction Γ B) : Step (.andER (.andI d e)) e
  | impI {Γ : List (Ty Atom)} {A B : Ty Atom} (h : IsType A)
      {d e : Deduction (A :: Γ) B} : Step d e → Step (.impI h d) (.impI h e)
  | impEL {Γ : List (Ty Atom)} {A B : Ty Atom}
      {d e : Deduction Γ (.arr A B)} (a : Deduction Γ A) :
      Step d e → Step (.impE d a) (.impE e a)
  | impER {Γ : List (Ty Atom)} {A B : Ty Atom}
      (f : Deduction Γ (.arr A B)) {d e : Deduction Γ A} :
      Step d e → Step (.impE f d) (.impE f e)
  | andIL {Γ : List (Ty Atom)} {A B : Ty Atom}
      {d e : Deduction Γ A} (b : Deduction Γ B) : Step d e → Step (.andI d b) (.andI e b)
  | andIR {Γ : List (Ty Atom)} {A B : Ty Atom}
      (a : Deduction Γ A) {d e : Deduction Γ B} : Step d e → Step (.andI a d) (.andI a e)
  | andEL {Γ : List (Ty Atom)} {A B : Ty Atom} {d e : Deduction Γ (.prod A B)} :
      Step d e → Step (.andEL d) (.andEL e)
  | andER {Γ : List (Ty Atom)} {A B : Ty Atom} {d e : Deduction Γ (.prod A B)} :
      Step d e → Step (.andER d) (.andER e)

end Deduction

/-- Full beta and projection reduction, without value restrictions. -/
inductive BetaProjection {Atom : Type u} : {Γ : List (Ty Atom)} → {A : Ty Atom} →
    Tm Γ A → Tm Γ A → Prop where
  | beta {Γ : List (Ty Atom)} {A B : Ty Atom} (body : Tm (A :: Γ) B) (a : Tm Γ A) :
      BetaProjection (.app (.lam body) a) (Tm.instantiate body a)
  | fstPair {Γ : List (Ty Atom)} {A B : Ty Atom} (a : Tm Γ A) (b : Tm Γ B) :
      BetaProjection (.fst (.pair a b)) a
  | sndPair {Γ : List (Ty Atom)} {A B : Ty Atom} (a : Tm Γ A) (b : Tm Γ B) :
      BetaProjection (.snd (.pair a b)) b
  | lam {Γ : List (Ty Atom)} {A B : Ty Atom} {t s : Tm (A :: Γ) B} :
      BetaProjection t s → BetaProjection (.lam t) (.lam s)
  | appL {Γ : List (Ty Atom)} {A B : Ty Atom} {t s : Tm Γ (.arr A B)} (a : Tm Γ A) :
      BetaProjection t s → BetaProjection (.app t a) (.app s a)
  | appR {Γ : List (Ty Atom)} {A B : Ty Atom} (f : Tm Γ (.arr A B)) {t s : Tm Γ A} :
      BetaProjection t s → BetaProjection (.app f t) (.app f s)
  | pairL {Γ : List (Ty Atom)} {A B : Ty Atom} {t s : Tm Γ A} (b : Tm Γ B) :
      BetaProjection t s → BetaProjection (.pair t b) (.pair s b)
  | pairR {Γ : List (Ty Atom)} {A B : Ty Atom} (a : Tm Γ A) {t s : Tm Γ B} :
      BetaProjection t s → BetaProjection (.pair a t) (.pair a s)
  | fst {Γ : List (Ty Atom)} {A B : Ty Atom} {t s : Tm Γ (.prod A B)} :
      BetaProjection t s → BetaProjection (.fst t) (.fst s)
  | snd {Γ : List (Ty Atom)} {A B : Ty Atom} {t s : Tm Γ (.prod A B)} :
      BetaProjection t s → BetaProjection (.snd t) (.snd s)

/-- Full reduction restricted to fragment terms. -/
def TermStep {Atom : Type u} {Γ : List (Ty Atom)} {A : Ty Atom} (t s : Term Γ A) : Prop :=
  BetaProjection t.val s.val

/-- The context position of a typed variable. -/
def parcelIndex {Atom : Type u} : {Γ : List (Ty Atom)} → {A : Ty Atom} → Var Γ A → Nat
  | _, _, .zero => 0
  | _, _, .succ x => parcelIndex x + 1

/-- Remove the bound parcel and restore older context positions. -/
def discharge (s : Set Nat) : Set Nat := {i | i + 1 ∈ s}

/-- Undischarged parcels occurring in a deduction, with multiplicity forgotten. -/
def Deduction.free {Atom : Type u} : {Γ : List (Ty Atom)} → {A : Ty Atom} →
    Deduction Γ A → Set Nat
  | _, _, .hyp _ x => {parcelIndex x}
  | _, _, .andI d e | _, _, .impE d e => d.free ∪ e.free
  | _, _, .andEL d | _, _, .andER d => d.free
  | _, _, .impI _ d => discharge d.free

/-- Free context positions of the existing typed syntax. -/
def freeVariables {Atom : Type u} : {Γ : List (Ty Atom)} → {A : Ty Atom} → Tm Γ A → Set Nat
  | _, _, .var x => {parcelIndex x}
  | _, _, .lam t => discharge (freeVariables t)
  | _, _, .app t s | _, _, .pair t s => freeVariables t ∪ freeVariables s
  | _, _, .fst t | _, _, .snd t | _, _, .inl t | _, _, .inr t => freeVariables t
  | _, _, .case t l r => freeVariables t ∪ discharge (freeVariables l) ∪
      discharge (freeVariables r)
  | _, _, .ite c t e => freeVariables c ∪ freeVariables t ∪ freeVariables e
  | _, _, .letIn t s => freeVariables t ∪ discharge (freeVariables s)
  | _, _, .unit | _, _, .tt | _, _, .ff => ∅

/-- A normal object has no outgoing reduction step. -/
def Normal {X : Type u} (r : X → X → Prop) (x : X) : Prop := ∀ y, ¬ r x y

/-- A normal form is reached by finitely many reduction steps. -/
def HasNormalForm {X : Type u} (r : X → X → Prop) (x : X) : Prop :=
  ∃ y, Relation.ReflTransGen r x y ∧ Normal r y

/-- The constructor, free-parcel and reduction laws of the Curry–Howard isomorphism. -/
structure Correspondence {Atom : Type u}
    (e : ∀ (Γ : List (Ty Atom)) (A : Ty Atom), Deduction Γ A ≃ Term Γ A) : Prop where
  hyp : ∀ (Γ : List (Ty Atom)) (A : Ty Atom) (h : IsType A) (x : Var Γ A),
    (e Γ A (.hyp h x)).val = .var x
  andI : ∀ (Γ : List (Ty Atom)) (A B : Ty Atom) (d : Deduction Γ A) (f : Deduction Γ B),
    (e Γ (.prod A B) (.andI d f)).val = .pair (e Γ A d).val (e Γ B f).val
  andEL : ∀ (Γ : List (Ty Atom)) (A B : Ty Atom) (d : Deduction Γ (.prod A B)),
    (e Γ A (.andEL d)).val = .fst (e Γ (.prod A B) d).val
  andER : ∀ (Γ : List (Ty Atom)) (A B : Ty Atom) (d : Deduction Γ (.prod A B)),
    (e Γ B (.andER d)).val = .snd (e Γ (.prod A B) d).val
  impI : ∀ (Γ : List (Ty Atom)) (A B : Ty Atom) (h : IsType A)
    (d : Deduction (A :: Γ) B),
    (e Γ (.arr A B) (.impI h d)).val = .lam (e (A :: Γ) B d).val
  impE : ∀ (Γ : List (Ty Atom)) (A B : Ty Atom)
    (f : Deduction Γ (.arr A B)) (d : Deduction Γ A),
    (e Γ B (.impE f d)).val = .app (e Γ (.arr A B) f).val (e Γ A d).val
  free : ∀ (Γ : List (Ty Atom)) (A : Ty Atom) (d : Deduction Γ A)
    (labels : Nat → Int) (_hlabels : Function.Injective labels),
    labels '' d.free = labels '' freeVariables (e Γ A d).val
  step : ∀ (Γ : List (Ty Atom)) (A : Ty Atom) (d f : Deduction Γ A),
    Deduction.Step d f ↔ TermStep (e Γ A d) (e Γ A f)
  reduction : ∀ (Γ : List (Ty Atom)) (A : Ty Atom) (d f : Deduction Γ A),
    Relation.ReflTransGen Deduction.Step d f ↔
      Relation.ReflTransGen TermStep (e Γ A d) (e Γ A f)
  conversion : ∀ (Γ : List (Ty Atom)) (A : Ty Atom) (d f : Deduction Γ A),
    Relation.EqvGen Deduction.Step d f ↔ Relation.EqvGen TermStep (e Γ A d) (e Γ A f)
  normal : ∀ (Γ : List (Ty Atom)) (A : Ty Atom) (d : Deduction Γ A),
    Normal Deduction.Step d ↔ Normal TermStep (e Γ A d)
  normalization : ∀ (Γ : List (Ty Atom)) (A : Ty Atom),
    (∀ t : Term Γ A, HasNormalForm TermStep t) ↔
      (∀ d : Deduction Γ A, HasNormalForm Deduction.Step d)

/-- **Curry–Howard correspondence for conjunction and implication.** Reading atomic,
product and function types as formulas, labelled natural deductions and intrinsically
typed terms are in bijection by the six constructor equations in `Correspondence`.
Free parcels correspond to free variables for any injective integer labelling of context
positions; equal formulas at distinct positions remain distinct. De Bruijn binders present
both syntaxes up to renaming bound parcel/variable names, with vacuous discharge permitted.
The bijection preserves and reflects full introduction–elimination detour reduction,
beta/projection conversion and normality. Consequently the normal-form theorem for terms
transports to normalization of deductions; `normalization` asserts this equivalence of
theorems, without separately asserting normalization.

Sources: J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University
Press, 1989, Chapter 3, §§3.5–3.6, https://www.paultaylor.eu/stable/prot.pdf;
W. A. Howard, “The formulae-as-types notion of construction”, in *To H. B. Curry:
Essays on Combinatory Logic, Lambda Calculus and Formalism*, Academic Press, 1980. -/
theorem_wanted curryHoward_correspondence (Atom : Type u) :
  ∃ e : ∀ (Γ : List (Ty Atom)) (A : Ty Atom), Deduction Γ A ≃ Term Γ A,
    Correspondence e

end Cslib.Languages.LambdaCalculus.StlcExtended.CurryHoward
