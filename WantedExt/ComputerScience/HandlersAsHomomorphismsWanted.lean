/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Types.Basic

@[expose] public section

universe u

namespace AlgebraicEffects

open CategoryTheory

/-- An operation has parameters and a finite family of possibly infinite argument arities. -/
structure Signature where
  Op : Type u
  Param : Op → Type u
  count : Op → Nat
  Arg : (o : Op) → Fin (count o) → Type u

/-- Effect terms with return values in `A`. -/
inductive Term (σ : Signature.{u}) (A : Type u) : Type u where
  | ret : A → Term σ A
  | op (o : σ.Op) (p : σ.Param o)
      (args : (i : Fin (σ.count o)) → σ.Arg o i → Term σ A) : Term σ A

/-- An interpretation of all operations on a carrier. -/
abbrev Operations (σ : Signature.{u}) (M : Type u) :=
  (o : σ.Op) → σ.Param o → ((i : Fin (σ.count o)) → σ.Arg o i → M) → M

/-- Interpret a term using operation clauses and a return-value interpretation. -/
def Term.eval {σ : Signature.{u}} {A M : Type u} (ops : Operations σ M)
    (g : A → M) : Term σ A → M
  | .ret a => g a
  | .op o p args => ops o p fun i x => (args i x).eval ops g

/-- An effect theory, with equations in arbitrary sets of variables. -/
structure Theory where
  signature : Signature.{u}
  Equation : Type u
  Vars : Equation → Type u
  lhs : (e : Equation) → Term signature (Vars e)
  rhs : (e : Equation) → Term signature (Vars e)

/-- A correct handler: its operation clauses satisfy every equation under every valuation. -/
structure Model (T : Theory.{u}) where
  carrier : Type u
  ops : Operations T.signature carrier
  laws : ∀ (e : T.Equation) (g : T.Vars e → carrier),
    (T.lhs e).eval ops g = (T.rhs e).eval ops g

/-- A map of models commutes with each interpreted operation. -/
def Model.Hom {T : Theory.{u}} (M N : Model T) :=
  { f : M.carrier → N.carrier //
    ∀ (o : T.signature.Op) (p : T.signature.Param o)
      (args : (i : Fin (T.signature.count o)) → T.signature.Arg o i → M.carrier),
      f (M.ops o p args) = N.ops o p (fun i x => f (args i x)) }

instance modelCategory (T : Theory.{u}) : Category (Model T) where
  Hom := Model.Hom
  id M := ⟨id, fun _ _ _ => rfl⟩
  comp f g := ⟨g.val ∘ f.val, fun o p args => by
    change g.val (f.val _) = _
    rw [f.property, g.property]
    rfl⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- Forget the operation interpretations and equations. -/
def forget (T : Theory.{u}) : Model T ⥤ Type u where
  obj M := M.carrier
  map f := TypeCat.ofHom f.val

/-- The exception theory has one nullary raise per exception and no equations. -/
def exceptionTheory (E : Type u) : Theory.{u} where
  signature :=
    { Op := E
      Param := fun _ => PUnit
      count := fun _ => 0
      Arg := fun _ i => Fin.elim0 i }
  Equation := PEmpty
  Vars := fun e => nomatch e
  lhs := fun e => nomatch e
  rhs := fun e => nomatch e

/-- An exception handler chooses an outcome for each raise. -/
def exceptionModel (E M : Type u) (onRaise : E → M) : Model (exceptionTheory E) where
  carrier := M
  ops := fun e _ _ => onRaise e
  laws := fun e => nomatch e

/-- Handlers are the unique homomorphisms from free models extending the return clause.
Every effect theory has a free-model functor left adjoint to its forgetful functor; the
induced monad is `adj.toMonad`, with computations in its underlying free-model carrier.
A handler evaluates a computation by applying the corresponding adjoint transpose.
For exceptions the free model is `A ⊕ E`, its unit inserts returned values, and handlers
are exactly `Sum.elim g onRaise`, including every homomorphism out of that free model.
Argument indexing sets and carriers may be infinite.

Source: G. Plotkin and M. Pretnar, *Handlers of algebraic effects*, ESOP 2009,
LNCS 5502, pp. 80–94, §§2, 3 and 5.1,
https://homepages.inf.ed.ac.uk/gdp/publications/Effect_Handlers.pdf. -/
theorem_wanted handlers_as_homomorphisms :
    ∃ (F : (T : Theory.{u}) → Type u ⥤ Model T)
      (adj : ∀ T, F T ⊣ forget T),
      (∀ (T : Theory.{u}) (A : Type u) (M : Model T) (g : A → M.carrier),
        ∃ h : (F T).obj A ⟶ M,
          (∀ a, h.val ((adj T).unit.app A a) = g a) ∧
          (∀ k : (F T).obj A ⟶ M,
            (∀ a, k.val ((adj T).unit.app A a) = g a) → k = h) ∧
          (∀ t : (adj T).toMonad.obj A,
            h.val t = (((adj T).homEquiv A M).symm (TypeCat.ofHom g)).val t)) ∧
      (∀ (E A : Type u),
        ∃ i : (F (exceptionTheory E)).obj A ≅ exceptionModel E (A ⊕ E) Sum.inr,
          (∀ a, i.hom.val ((adj (exceptionTheory E)).unit.app A a) = Sum.inl a) ∧
          (∀ (M : Type u) (onRaise : E → M) (g : A → M),
            ∃ h : exceptionModel E (A ⊕ E) Sum.inr ⟶ exceptionModel E M onRaise,
              (∀ a, h.val (Sum.inl a) = g a) ∧
              (∀ k : exceptionModel E (A ⊕ E) Sum.inr ⟶ exceptionModel E M onRaise,
                (∀ a, k.val (Sum.inl a) = g a) → k = h) ∧
              h.val = Sum.elim g onRaise) ∧
          (∀ (M : Type u) (onRaise : E → M)
            (h : exceptionModel E (A ⊕ E) Sum.inr ⟶ exceptionModel E M onRaise),
            h.val = Sum.elim (h.val ∘ Sum.inl) onRaise))

end AlgebraicEffects
