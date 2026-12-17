/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Syntax

/-!
# Term rewriting systems

This file gives the legal rule sets of a term rewriting system over a first-order language and
their one-step rewrite relations, the least relation containing every substitution instance of a
rule and closed under replacement in one argument of a function symbol.
-/

@[expose] public section

namespace FirstOrder.Language.TermRewritingWanted

universe u v w

/-- Every variable of `r` occurs in `l`, without requiring decidable equality on `V`. -/
def variablesContained (L : Language.{u, v}) (V : Type w) (r l : L.Term V) : Prop := by
  classical
  exact r.varFinset ⊆ l.varFinset

/-- A relation is closed in one argument if replacing that argument by a related term gives related
applications of the same function symbol, with all other arguments fixed. -/
def ContextClosed (L : Language.{u, v}) (V : Type w)
    (S : L.Term V → L.Term V → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (args : Fin n → L.Term V) (i : Fin n)
    (s t : L.Term V), S s t →
      S (.func f (Function.update args i s)) (.func f (Function.update args i t))

/-- For a language `L` and variable type `V`, this structure gives a predicate on sets of term pairs
and a step relation for each set. A set is legal exactly when each left side is not a variable and
every variable of the right side occurs on the left. For a legal set, the step relation is the least
relation containing every substitution instance of its pairs and closed under replacement in one
argument of a function symbol. -/
structure TermRewritingSemantics (L : Language.{u, v}) (V : Type w) where
  /-- Predicate recognizing legal sets of rewrite rules. -/
  isSystem : Set (L.Term V × L.Term V) → Prop
  /-- Exactly the rules with a nonvariable left side and no new variables on the right. -/
  isSystem_iff : ∀ (R : Set (L.Term V × L.Term V)),
    isSystem R ↔ ∀ (l r : L.Term V), (l, r) ∈ R →
      (∀ x : V, l ≠ .var x) ∧ variablesContained L V r l
  /-- The associated one-step rewrite relation. -/
  step : Set (L.Term V × L.Term V) → L.Term V → L.Term V → Prop
  /-- Every substitution instance of a rule is a rewrite step. -/
  rule_step : ∀ (R : Set (L.Term V × L.Term V)), isSystem R →
    ∀ (l r : L.Term V), (l, r) ∈ R → ∀ (σ : V → L.Term V),
      step R (l.subst σ) (r.subst σ)
  /-- For a legal system, the step relation is closed under replacement in one argument of a
  function symbol. -/
  context_step : ∀ (R : Set (L.Term V × L.Term V)), isSystem R →
    ContextClosed L V (step R)
  /-- No steps are added beyond those forced by rule instances and context closure. -/
  least : ∀ (R : Set (L.Term V × L.Term V)), isSystem R →
    ∀ (S : L.Term V → L.Term V → Prop),
      (∀ (l r : L.Term V), (l, r) ∈ R → ∀ (σ : V → L.Term V),
        S (l.subst σ) (r.subst σ)) →
      ContextClosed L V S → ∀ (s t : L.Term V), step R s t → S s t

/-- **Term rewriting systems.** Over an arbitrary signature `L` and variable type `V`, a system is
precisely a set of rules `l → r` with a nonvariable left side and every variable of `r` occurring in
`l`. Its one-step rewrite relation is the least relation containing every substitution instance of
every rule and closed under replacement in one argument of a function symbol.

Sources: U. Waldmann, *Automated Reasoning*, lecture notes, 2019/20, §4.2,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf;
F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998. -/
public def termRewritingSemantics (L : Language.{u, v}) (V : Type w) :
    TermRewritingSemantics L V where
  isSystem R := ∀ (l r : L.Term V), (l, r) ∈ R →
    (∀ x : V, l ≠ .var x) ∧ variablesContained L V r l
  isSystem_iff _ := Iff.rfl
  step R s t := ∀ (S : L.Term V → L.Term V → Prop),
    (∀ (l r : L.Term V), (l, r) ∈ R → ∀ (σ : V → L.Term V), S (l.subst σ) (r.subst σ)) →
      ContextClosed L V S → S s t
  rule_step _ _ l r h σ _ hS _ := hS l r h σ
  context_step := by
    intro _ _ _ f args i s t hst S hS hC
    exact hC f args i s t (hst S hS hC)
  least _ _ S hS hC _ _ h := h S hS hC

end FirstOrder.Language.TermRewritingWanted
