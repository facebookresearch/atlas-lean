/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Languages.CCS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.PFun

/-!
# May and must testing preorders

The CCS model with undefinedness, observers, and maximal silent computations.
-/

@[expose] public section

namespace Cslib.CCS.Testing

/-- Partial injective CCS relabellings, fixing `τ` and preserving visible complements. -/
structure Relabelling (Name : Type*) where
  map : PFun (Act Name) (Act Name)
  tau : Act.τ ∈ map Act.τ
  injective : ∀ a b c, c ∈ map a → c ∈ map b → a = b
  complement : ∀ a b c, Act.Co a b → c ∈ map a →
    ∃ d, d ∈ map b ∧ Act.Co c d

/-- Observer actions: `some μ` is a CCS action and `none` is success `ω`. -/
abbrev Action (Name : Type*) := Option (Act Name)

instance {Name : Type*} : HasTau (Action Name) := ⟨some Act.τ⟩

/-- CCS with undefinedness and binding recursion; `fix` binds de Bruijn index `0`. -/
inductive Term (Name : Type*) where
  | var (index : ℕ)
  | nil
  | omega
  | prefix (action : Action Name) (body : Term Name)
  | choice (left right : Term Name)
  | parallel (left right : Term Name)
  | relabel (relabeling : Relabelling Name) (body : Term Name)
  | fix (body : Term Name)

/-- All free indices are below the number of enclosing recursion binders. -/
def Term.ClosedAt {Name : Type*} (depth : ℕ) : Term Name → Prop
  | .var i => i < depth
  | .nil | .omega => True
  | .prefix _ p | .relabel _ p => p.ClosedAt depth
  | .choice p q | .parallel p q => p.ClosedAt depth ∧ q.ClosedAt depth
  | .fix p => p.ClosedAt (depth + 1)

/-- Ordinary CCS terms have no success prefixes. -/
def Term.NoSuccess {Name : Type*} : Term Name → Prop
  | .var _ | .nil | .omega => True
  | .prefix a p => a.isSome ∧ p.NoSuccess
  | .choice p q | .parallel p q => p.NoSuccess ∧ q.NoSuccess
  | .relabel _ p | .fix p => p.NoSuccess

/-- Closed CCS processes. -/
abbrev Process (Name : Type*) := {p : Term Name // p.ClosedAt 0 ∧ p.NoSuccess}

/-- Closed observers, with the additional success action. -/
abbrev Observer (Name : Type*) := {o : Term Name // o.ClosedAt 0}

/-- Lift a de Bruijn renaming through a recursion binder. -/
def liftRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Rename free variables, lifting the renaming under recursion. -/
def Term.rename {Name : Type*} (ρ : ℕ → ℕ) : Term Name → Term Name
  | .var i => .var (ρ i)
  | .nil => .nil
  | .omega => .omega
  | .prefix a p => .prefix a (p.rename ρ)
  | .choice p q => .choice (p.rename ρ) (q.rename ρ)
  | .parallel p q => .parallel (p.rename ρ) (q.rename ρ)
  | .relabel S p => .relabel S (p.rename ρ)
  | .fix p => .fix (p.rename (liftRen ρ))

/-- Lift a capture-avoiding substitution through a recursion binder. -/
def liftSub {Name : Type*} (σ : ℕ → Term Name) : ℕ → Term Name
  | 0 => .var 0
  | i + 1 => (σ i).rename Nat.succ

/-- Capture-avoiding parallel substitution. -/
def Term.subst {Name : Type*} (σ : ℕ → Term Name) : Term Name → Term Name
  | .var i => σ i
  | .nil => .nil
  | .omega => .omega
  | .prefix a p => .prefix a (p.subst σ)
  | .choice p q => .choice (p.subst σ) (q.subst σ)
  | .parallel p q => .parallel (p.subst σ) (q.subst σ)
  | .relabel S p => .relabel S (p.subst σ)
  | .fix p => .fix (p.subst (liftSub σ))

/-- Substitute for index `0` and remove its binder. -/
def single {Name : Type*} (p : Term Name) : ℕ → Term Name
  | 0 => p
  | i + 1 => .var i

/-- Unfold a binding recursion once. -/
def Term.unfold {Name : Type*} (body : Term Name) : Term Name :=
  body.subst (single (.fix body))

/-- CCS structural operational semantics; success is fixed by observer relabellings. -/
inductive Step {Name : Type*} : Term Name → Action Name → Term Name → Prop where
  | prefix (a : Action Name) (p : Term Name) : Step (.prefix a p) a p
  | choiceLeft {p q p' : Term Name} {a : Action Name} :
      Step p a p' → Step (.choice p q) a p'
  | choiceRight {p q q' : Term Name} {a : Action Name} :
      Step q a q' → Step (.choice p q) a q'
  | parallelLeft {p q p' : Term Name} {a : Action Name} :
      Step p a p' → Step (.parallel p q) a (.parallel p' q)
  | parallelRight {p q q' : Term Name} {a : Action Name} :
      Step q a q' → Step (.parallel p q) a (.parallel p q')
  | synchronize {p q p' q' : Term Name} {a b : Act Name} :
      Step p (some a) p' → Step q (some b) q' → Act.Co a b →
      Step (.parallel p q) (some Act.τ) (.parallel p' q')
  | relabel {p p' : Term Name} {a b : Act Name} {S : Relabelling Name} :
      Step p (some a) p' → b ∈ S.map a →
      Step (.relabel S p) (some b) (.relabel S p')
  | relabelSuccess {p p' : Term Name} {S : Relabelling Name} :
      Step p none p' → Step (.relabel S p) none (.relabel S p')
  | unfoldRec {body p' : Term Name} {a : Action Name} :
      Step body.unfold a p' → Step (.fix body) a p'

/-- Syntactic convergence, by finite unfolding of unguarded recursion. Prefixes guard their
continuations; there is no convergence rule for `Ω` or an unguarded recursive variable. -/
inductive Converges {Name : Type*} : Term Name → Prop where
  | nil : Converges .nil
  | prefix (a : Action Name) (p : Term Name) : Converges (.prefix a p)
  | choice {p q : Term Name} : Converges p → Converges q → Converges (.choice p q)
  | parallel {p q : Term Name} : Converges p → Converges q → Converges (.parallel p q)
  | relabel {p : Term Name} {S : Relabelling Name} :
      Converges p → Converges (.relabel S p)
  | unfoldRec {body : Term Name} : Converges body.unfold → Converges (.fix body)

/-- The LTS of observer terms. -/
def termLTS (Name : Type*) : LTS (Term Name) (Action Name) := ⟨Step⟩

/-- Success is enabled, without requiring the success transition to be taken. -/
def SuccessEnabled {Name : Type*} (o : Term Name) : Prop :=
  (termLTS Name).HasOutLabel o none

/-- A testing state retains the observer and process components. -/
abbrev Configuration (Name : Type*) := Term Name × Term Name

/-- The CCS LTS on observer/process pairs, with observer first. -/
def testingLTS (Name : Type*) : LTS (Configuration Name) (Action Name) where
  Tr s a t := Step (.parallel s.1 s.2) a (.parallel t.1 t.2)

/-- Maximal silent computations, including zero-step finite and all infinite computations. -/
inductive Computation {Name : Type*} (initial : Configuration Name) where
  | finite (length : ℕ) (last : Configuration Name) (states : List (Configuration Name))
      (execution : (testingLTS Name).Execution initial
        (List.replicate length (some Act.τ)) last states)
      (maximal : ¬(termLTS Name).HasOutLabel (.parallel last.1 last.2) (some Act.τ))
  | infinite (states : ωSequence (Configuration Name)) (start : states 0 = initial)
      (execution : (testingLTS Name).OmegaExecution states ⟨fun _ => some Act.τ⟩)

/-- Indices of the states actually visited, including the initial and any final state. -/
def Computation.Index {Name : Type*} {initial : Configuration Name} :
    Computation initial → Type
  | .finite _ _ states _ _ => Fin states.length
  | .infinite _ _ _ => ℕ

/-- The state visited at a computation index. -/
def Computation.state {Name : Type*} {initial : Configuration Name}
    (c : Computation initial) : c.Index → Configuration Name :=
  match c with
  | .finite _ _ states _ _ => fun i => states.get i
  | .infinite states _ _ => fun i => states i

/-- The chronological position of a computation index. -/
def Computation.time {Name : Type*} {initial : Configuration Name}
    (c : Computation initial) : c.Index → ℕ :=
  match c with
  | .finite _ _ _ _ _ => fun i => i.val
  | .infinite _ _ _ => id

/-- Satisfaction, three testing relations, and their associated equivalences. -/
structure TestingRelations (Name : Type*) where
  maySatisfies : Process Name → Observer Name → Prop
  mustSatisfies : Process Name → Observer Name → Prop
  may : Process Name → Process Name → Prop
  must : Process Name → Process Name → Prop
  test : Process Name → Process Name → Prop
  mayEquiv : Process Name → Process Name → Prop
  mustEquiv : Process Name → Process Name → Prop
  testEquiv : Process Name → Process Name → Prop

/-- **May, must, and testing preorders and equivalences for CCS.** Construct satisfaction and
testing relations on all closed processes of `Term`, with variables, `NIL`, undefined `Ω`,
prefixes, choice, parallel composition, partial injective complement-preserving relabellings
fixing `τ`, and binding recursion. Observers have the same syntax and the additional success
action `ω`; their relabellings fix success. `Step` includes complementary visible actions
synchronizing into `τ`, and `Converges` is syntactic convergence, allowing guarded recursion
and guarded `Ω`, independently of the existence of infinite silent executions.

May satisfaction is finite silent reachability of enabled success. Must satisfaction requires
every maximal silent computation to enable observer success eventually, and to have enabled
success no later than every nonconvergent state. Computations include their initial state,
finite computations ending without an outgoing silent transition, and infinite computations,
with no fairness assumption. The may and must preorders quantify over every observer; the
testing preorder is their intersection. Each equivalence is its preorder intersected with its
converse, and the resulting relations are preorders and equivalence relations, respectively.

Source: R. De Nicola and M. C. B. Hennessy, *Testing equivalences for processes*, Theoretical
Computer Science 34(1–2):83–133 (1984), Sections 1.2, 2.1, and 2.2:
https://www.scss.tcd.ie/Matthew.Hennessy/pubs/old/TCS84.pdf. -/
def_wanted testingPreorders (Name : Type*) :
    {R : TestingRelations Name //
      (∀ (p : Process Name) (o : Observer Name), R.maySatisfies p o ↔
        ∃ s : Configuration Name,
          (testingLTS Name).τSTr (o.val, p.val) s ∧ SuccessEnabled s.1) ∧
      (∀ (p : Process Name) (o : Observer Name), R.mustSatisfies p o ↔
        ∀ c : Computation (o.val, p.val),
          (∃ n : c.Index, SuccessEnabled (c.state n).1) ∧
          (∀ k : c.Index, ¬Converges (.parallel (c.state k).1 (c.state k).2) →
            ∃ j : c.Index, c.time j ≤ c.time k ∧ SuccessEnabled (c.state j).1)) ∧
      (∀ p q : Process Name, R.may p q ↔
        ∀ o : Observer Name, R.maySatisfies p o → R.maySatisfies q o) ∧
      (∀ p q : Process Name, R.must p q ↔
        ∀ o : Observer Name, R.mustSatisfies p o → R.mustSatisfies q o) ∧
      (∀ p q : Process Name, R.test p q ↔ R.may p q ∧ R.must p q) ∧
      (∀ p q : Process Name, R.mayEquiv p q ↔ R.may p q ∧ R.may q p) ∧
      (∀ p q : Process Name, R.mustEquiv p q ↔ R.must p q ∧ R.must q p) ∧
      (∀ p q : Process Name, R.testEquiv p q ↔ R.test p q ∧ R.test q p) ∧
      IsPreorder (Process Name) R.may ∧ IsPreorder (Process Name) R.must ∧
      IsPreorder (Process Name) R.test ∧
      Equivalence R.mayEquiv ∧ Equivalence R.mustEquiv ∧ Equivalence R.testEquiv}

end Cslib.CCS.Testing
