/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Logics.Propositional.NaturalDeduction.Basic

@[expose] public section

namespace WantedExt.Logic.IntuitionisticNaturalDeductionWanted

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

universe u v

/-- Closure under assumption and the introduction and elimination rules for the three
binary connectives; no rule for falsum is included. -/
def ConnectiveRules {Atom : Type u} (R : Ctx Atom → Proposition Atom → Prop) : Prop := by
  classical
  exact
    (∀ (Γ : Ctx Atom) (A : Proposition Atom), A ∈ Γ → R Γ A) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ A → R Γ B → R Γ (.and A B)) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ (.and A B) → R Γ A) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ (.and A B) → R Γ B) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ A → R Γ (.or A B)) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ B → R Γ (.or A B)) ∧
    (∀ (Γ : Ctx Atom) (A B C : Proposition Atom),
      R (insert A Γ) C → R (insert B Γ) C → R Γ (.or A B) → R Γ C) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R (insert A Γ) B → R Γ (.imp A B)) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ (.imp A B) → R Γ A → R Γ B)

/-- IPC derivability in CSLib's finite-context natural deduction system, with no extra axioms.
Classical equality is used only to represent finite sets, without restricting the atom type. -/
def Derives {Atom : Type u} (Γ : Ctx Atom) (A : Proposition Atom) : Prop := by
  classical
  exact Nonempty (Derivation (IPL Atom) Γ A)

/-- Derivability from an arbitrary set through a finite supporting subset. -/
def SetDerives {Atom : Type u} (Γ : Set (Proposition Atom)) (A : Proposition Atom) : Prop :=
  ∃ Δ : Ctx Atom, (Δ : Set (Proposition Atom)) ⊆ Γ ∧ Derives Δ A

/-- Encode falsum as the distinguished atom `none`, and variables as atoms `some a`. -/
def encode {Atom : Type u} : Proposition Atom → Proposition (Option Atom)
  | .atom a => .atom (some a)
  | .falsum => .atom none
  | .and A B => .and (encode A) (encode B)
  | .or A B => .or (encode A) (encode B)
  | .imp A B => .imp (encode A) (encode B)

/-- Encode a finite context in the distinguished-atom presentation. -/
noncomputable def encodeCtx {Atom : Type u} (Γ : Ctx Atom) : Ctx (Option Atom) := by
  classical
  exact Γ.image encode

/-- The least relation satisfying the connective rules and every ex-falso axiom, with
`none` the distinguished falsum atom. The separate falsum constructor has no elimination rule. -/
def MinimalDerives {Atom : Type u} (Γ : Ctx (Option Atom))
    (A : Proposition (Option Atom)) : Prop :=
  ∀ R : Ctx (Option Atom) → Proposition (Option Atom) → Prop,
    ConnectiveRules R →
    (∀ (Δ : Ctx (Option Atom)) (B : Proposition (Option Atom)),
      R Δ (.imp (.atom none) B)) → R Γ A

/-- Extend the distinguished-atom presentation to arbitrary sets by finite support. -/
def MinimalSetDerives {Atom : Type u} (Γ : Set (Proposition (Option Atom)))
    (A : Proposition (Option Atom)) : Prop :=
  ∃ Δ : Ctx (Option Atom), (Δ : Set (Proposition (Option Atom))) ⊆ Γ ∧ MinimalDerives Δ A

/-- Apply CSLib's formula substitution to a finite context. -/
noncomputable def substCtx {Atom : Type u} {Atom' : Type v}
    (σ : Atom → Proposition Atom') (Γ : Ctx Atom) : Ctx Atom' := by
  classical
  exact Γ.subst σ

/-- Natural deduction for intuitionistic propositional logic: CSLib formulas have variables,
falsum, conjunction, disjunction and implication, with negation defined as implication to falsum.
Finite-context derivability is the least relation closed under assumption, all connective rules
and falsum elimination. Arbitrary contexts use finite support and agree with finite derivability.
Replacing falsum by a distinguished atom and adding all ex-falso axioms to the connective rules
gives the same sequents. Derivability is closed under weakening and substitution of formulas for
variables, including substitutions between arbitrary atom types; falsum itself is not substituted.
No finiteness or decidable-equality assumption is imposed on the atom types.

Source: M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
lecture notes (1998), published by Elsevier (2006), Studies in Logic and the Foundations of
Mathematics 149, §2.2, Definition 2.2.4, Figure 2.1 and Lemma 2.2.7. -/
public theorem_wanted naturalDeduction_holds (Atom : Type u) (Atom' : Type v) :
    (∀ A : Proposition Atom, A.neg = .imp A .falsum) ∧
    ConnectiveRules (Derives (Atom := Atom)) ∧
    (∀ (Γ : Ctx Atom) (A : Proposition Atom), Derives Γ .falsum → Derives Γ A) ∧
    (∀ R : Ctx Atom → Proposition Atom → Prop, ConnectiveRules R →
      (∀ (Γ : Ctx Atom) (A : Proposition Atom), R Γ .falsum → R Γ A) →
      ∀ (Γ : Ctx Atom) (A : Proposition Atom), Derives Γ A → R Γ A) ∧
    (∀ (Γ : Set (Proposition Atom)) (A : Proposition Atom),
      SetDerives Γ A ↔ ∃ Δ : Ctx Atom, (Δ : Set (Proposition Atom)) ⊆ Γ ∧ Derives Δ A) ∧
    (∀ (Γ : Ctx Atom) (A : Proposition Atom),
      SetDerives (Γ : Set (Proposition Atom)) A ↔ Derives Γ A) ∧
    (∀ (Γ : Ctx Atom) (A : Proposition Atom),
      Derives Γ A ↔ MinimalDerives (encodeCtx Γ) (encode A)) ∧
    (∀ (Γ : Set (Proposition Atom)) (A : Proposition Atom),
      SetDerives Γ A ↔ MinimalSetDerives (encode '' Γ) (encode A)) ∧
    (∀ (Γ Δ : Ctx Atom) (A : Proposition Atom), Γ ⊆ Δ → Derives Γ A → Derives Δ A) ∧
    (∀ (Γ Δ : Set (Proposition Atom)) (A : Proposition Atom),
      Γ ⊆ Δ → SetDerives Γ A → SetDerives Δ A) ∧
    (∀ (σ : Atom → Proposition Atom') (Γ : Ctx Atom) (A : Proposition Atom),
      Derives Γ A → Derives (substCtx σ Γ) (A.subst σ)) ∧
    (∀ (σ : Atom → Proposition Atom') (Γ : Set (Proposition Atom)) (A : Proposition Atom),
      SetDerives Γ A → SetDerives ((fun B => B.subst σ) '' Γ) (A.subst σ))

end WantedExt.Logic.IntuitionisticNaturalDeductionWanted
