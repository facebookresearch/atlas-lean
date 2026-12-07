/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.MultiSubst
public import Mathlib.Order.FixedPoints

/-!
# Howe's key lemma for call-by-value applicative similarity

Terms use CSLib's locally nameless syntax with natural numbers as an infinite supply of names.
An abstraction body is opened with a free name when considered in an extended context.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.Howe

open Term

/-- Locally closed terms whose free names belong to the context. -/
def InContext (Γ : Finset ℕ) (M : Term ℕ) : Prop := M.LC ∧ M.fv ⊆ Γ

/-- Call-by-value big-step evaluation of closed terms to closed abstractions. -/
inductive Eval : Term ℕ → Term ℕ → Prop
  | abs {P : Term ℕ} : InContext ∅ (.abs P) → Eval (.abs P) (.abs P)
  | app {M N P Q V : Term ℕ} :
      Eval M (.abs P) → Eval N (.abs Q) → Eval (Term.open' P (.abs Q)) V → Eval (.app M N) V

/-- The applicative simulation condition, testing the bodies on every closed value. -/
def SimCond (S : Term ℕ → Term ℕ → Prop) (M N : Term ℕ) : Prop :=
  InContext ∅ M ∧ InContext ∅ N ∧
    ∀ P, Eval M (.abs P) → ∃ Q, Eval N (.abs Q) ∧
      ∀ v, v.Value → InContext ∅ v → S (Term.open' P v) (Term.open' Q v)

/-- The monotone operator whose postfixed points are applicative simulations. -/
def simOp : (Term ℕ → Term ℕ → Prop) →o (Term ℕ → Term ℕ → Prop) where
  toFun := SimCond
  monotone' := by
    intro S T hST M N ⟨hM, hN, h⟩
    refine ⟨hM, hN, fun P hP => ?_⟩
    obtain ⟨Q, hQ, hv⟩ := h P hP
    exact ⟨Q, hQ, fun v hValue hClosed => hST _ _ (hv v hValue hClosed)⟩

/-- Applicative simulations on closed terms. -/
def IsAppSimulation (S : Term ℕ → Term ℕ → Prop) : Prop := S ≤ simOp S

/-- Applicative similarity, the greatest fixed point of the simulation operator. -/
def AppSimilar : Term ℕ → Term ℕ → Prop := simOp.gfp

/-- Open similarity quantifies over environments covering the context with closed values. -/
def OpenSimilar (Γ : Finset ℕ) (M N : Term ℕ) : Prop :=
  InContext Γ M ∧ InContext Γ N ∧
    ∀ E : Term.Env ℕ, Context.dom E = Γ →
      (∀ (x : ℕ) (v : Term ℕ), ⟨x, v⟩ ∈ E → v.Value ∧ InContext ∅ v) →
      AppSimilar (Term.multiSubst E M) (Term.multiSubst E N)

/-- Howe's contextual closure, with abstraction bodies opened at cofinitely many fresh names. -/
inductive HoweClosure (R : Finset ℕ → Term ℕ → Term ℕ → Prop) :
    Finset ℕ → Term ℕ → Term ℕ → Prop
  | fvar {Γ : Finset ℕ} {x : ℕ} {N : Term ℕ} :
      R Γ (.fvar x) N → HoweClosure R Γ (.fvar x) N
  | abs {Γ : Finset ℕ} {P Q N : Term ℕ} (L : Finset ℕ) :
      (∀ x, x ∉ Γ ∪ L →
        HoweClosure R (insert x Γ) (Term.open' P (.fvar x)) (Term.open' Q (.fvar x))) →
      R Γ (.abs Q) N → HoweClosure R Γ (.abs P) N
  | app {Γ : Finset ℕ} {M M' N N' P : Term ℕ} :
      HoweClosure R Γ M M' → HoweClosure R Γ N N' →
      R Γ (.app M' N') P → HoweClosure R Γ (.app M N) P

/-- **Howe's key lemma.** If a closed term evaluates by value to an abstraction and is
Howe-related under open applicative similarity to another term in the empty context, the
other term evaluates to an abstraction whose opened body is Howe-related to the first body
in the singleton context. Natural-number names provide the standard infinite variable supply.

Source: A. M. Pitts, *Howe's method for higher-order languages*, in D. Sangiorgi and J. Rutten
(eds.), *Advanced Topics in Bisimulation and Coinduction*, Cambridge University Press, 2011,
Chapter 5, Sections 5.2–5.5, especially Lemma 5.5.4 and the proof of Theorem 5.5.5:
https://www.cl.cam.ac.uk/~amp12/papers/howmho/howmho.pdf. -/
theorem_wanted exists_eval_abs_howeClosure {M N P : Term ℕ} (x : ℕ)
    (hEval : Eval M (.abs P)) (hHowe : HoweClosure OpenSimilar ∅ M N) :
    ∃ Q, Eval N (.abs Q) ∧
      HoweClosure OpenSimilar {x} (Term.open' P (.fvar x)) (Term.open' Q (.fvar x))

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Howe
