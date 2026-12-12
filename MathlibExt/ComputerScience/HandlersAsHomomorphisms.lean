/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Handlers as homomorphisms from free models

Effect signatures, terms, theories and models describe correct handlers. A quotient
of terms by agreement in every model gives a free-model adjunction. Its unique
extensions interpret handlers, and exception handlers are characterized by `Sum.elim`.

Source: G. Plotkin and M. Pretnar, *Handlers of algebraic effects*, ESOP 2009,
LNCS 5502, pp. 80–94, §§2, 3 and 5.1,
https://homepages.inf.ed.ac.uk/gdp/publications/Effect_Handlers.pdf.
-/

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

private theorem eval_map {σ : Signature.{u}} {A M N : Type u}
    (opsM : Operations σ M) (opsN : Operations σ N) (f : M → N)
    (hf : ∀ o p args, f (opsM o p args) = opsN o p (fun i x => f (args i x)))
    (g : A → M) (t : Term σ A) :
    f (t.eval opsM g) = t.eval opsN (f ∘ g) := by
  induction t with
  | ret a => rfl
  | op o p args ih =>
    simp only [Term.eval, hf]
    congr 1
    funext i x
    exact ih i x

private def semanticSetoid (T : Theory.{u}) (A : Type u) : Setoid (Term T.signature A) where
  r s t := ∀ (M : Model T) (g : A → M.carrier), s.eval M.ops g = t.eval M.ops g
  iseqv := ⟨fun _ _ _ => rfl, fun h M g => (h M g).symm,
    fun h k M g => (h M g).trans (k M g)⟩

private abbrev FreeCarrier (T : Theory.{u}) (A : Type u) := Quotient (semanticSetoid T A)

private def freeEval (T : Theory.{u}) (A : Type u) (M : Model T) (g : A → M.carrier) :
    FreeCarrier T A → M.carrier :=
  Quotient.lift (fun t => t.eval M.ops g) (fun _ _ h => h M g)

private noncomputable def freeOps (T : Theory.{u}) (A : Type u) :
    Operations T.signature (FreeCarrier T A) :=
  fun o p args => Quotient.mk _ (.op o p (fun i x => (args i x).out))

private theorem freeEval_out (T : Theory.{u}) (A : Type u) (M : Model T)
    (g : A → M.carrier) (t : FreeCarrier T A) :
    t.out.eval M.ops g = freeEval T A M g t := by
  change freeEval T A M g (Quotient.mk _ t.out) = _
  rw [Quotient.out_eq]

private theorem freeEval_ops (T : Theory.{u}) (A : Type u) (M : Model T)
    (g : A → M.carrier) (o : T.signature.Op) (p : T.signature.Param o)
    (args : (i : Fin (T.signature.count o)) → T.signature.Arg o i → FreeCarrier T A) :
    freeEval T A M g (freeOps T A o p args) =
      M.ops o p (fun i x => freeEval T A M g (args i x)) := by
  change M.ops o p (fun i x => (args i x).out.eval M.ops g) = _
  simp only [freeEval_out]

private theorem free_ext (T : Theory.{u}) (A : Type u) (s t : FreeCarrier T A)
    (h : ∀ (M : Model T) (g : A → M.carrier), freeEval T A M g s = freeEval T A M g t) :
    s = t := by
  induction s using Quotient.inductionOn with
  | h s =>
    induction t using Quotient.inductionOn with
    | h t => exact Quotient.sound h

private noncomputable def freeModel (T : Theory.{u}) (A : Type u) : Model T where
  carrier := FreeCarrier T A
  ops := freeOps T A
  laws e g := by
    apply free_ext
    intro M f
    rw [eval_map (freeOps T A) M.ops (freeEval T A M f) (freeEval_ops T A M f),
      eval_map (freeOps T A) M.ops (freeEval T A M f) (freeEval_ops T A M f)]
    exact M.laws e _

private def freeUnit (T : Theory.{u}) (A : Type u) (a : A) : FreeCarrier T A :=
  Quotient.mk _ (.ret a)

private noncomputable def freeHom (T : Theory.{u}) (A : Type u) (M : Model T)
    (g : A → M.carrier) : freeModel T A ⟶ M :=
  ⟨freeEval T A M g, freeEval_ops T A M g⟩

private theorem freeOps_mk (T : Theory.{u}) (A : Type u) (o : T.signature.Op)
    (p : T.signature.Param o)
    (args : (i : Fin (T.signature.count o)) → T.signature.Arg o i → Term T.signature A) :
    freeOps T A o p (fun i x => Quotient.mk _ (args i x)) =
      Quotient.mk _ (.op o p args) := by
  apply free_ext
  intro M g
  rw [freeEval_ops]
  rfl

private theorem freeHom_unique (T : Theory.{u}) (A : Type u) (M : Model T)
    (g : A → M.carrier) (h : freeModel T A ⟶ M)
    (hh : ∀ a, h.val (freeUnit T A a) = g a) : h = freeHom T A M g := by
  apply Subtype.ext
  funext t
  induction t using Quotient.inductionOn with
  | h t =>
    induction t with
    | ret a => exact hh a
    | op o p args ih =>
      change h.val (Quotient.mk _ (.op o p args)) = _
      rw [← freeOps_mk]
      change h.val ((freeModel T A).ops o p _) =
        (freeHom T A M g).val ((freeModel T A).ops o p _)
      rw [h.property o p (fun i x => Quotient.mk _ (args i x)),
        (freeHom T A M g).property o p (fun i x => Quotient.mk _ (args i x))]
      congr 1
      funext i x
      exact ih i x

private noncomputable def freeFunctor (T : Theory.{u}) : Type u ⥤ Model T where
  obj := freeModel T
  map f := freeHom T _ _ (fun a => freeUnit T _ (f a))
  map_id A := by
    symm
    apply freeHom_unique
    intro a
    rfl
  map_comp _ _ := by
    symm
    apply freeHom_unique
    intro a
    rfl

private noncomputable def freeEquiv (T : Theory.{u}) (A : Type u) (M : Model T) :
    ((freeFunctor T).obj A ⟶ M) ≃ (A ⟶ (forget T).obj M) where
  toFun h := TypeCat.ofHom (fun a => h.val (freeUnit T A a))
  invFun g := freeHom T A M g
  left_inv h := (freeHom_unique T A M _ h (fun _ => rfl)).symm
  right_inv _ := rfl

private noncomputable def freeAdj (T : Theory.{u}) : freeFunctor T ⊣ forget T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeEquiv T
      homEquiv_naturality_left_symm := fun _ _ => by
        symm
        apply freeHom_unique
        intro a
        rfl
      homEquiv_naturality_right := fun _ _ => rfl }

private theorem freeAdj_transpose (T : Theory.{u}) (A : Type u) (M : Model T)
    (g : A → M.carrier) :
    ((freeAdj T).homEquiv A M).symm (TypeCat.ofHom g) = freeHom T A M g := by
  simp only [freeAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private def exceptionHom (E A M : Type u) (onRaise : E → M) (g : A → M) :
    exceptionModel E (A ⊕ E) Sum.inr ⟶ exceptionModel E M onRaise :=
  ⟨Sum.elim g onRaise, fun _ _ _ => rfl⟩

private theorem exceptionHom_form (E A M : Type u) (onRaise : E → M)
    (h : exceptionModel E (A ⊕ E) Sum.inr ⟶ exceptionModel E M onRaise) :
    h.val = Sum.elim (h.val ∘ Sum.inl) onRaise := by
  funext t
  cases t with
  | inl a => rfl
  | inr e => exact h.property e PUnit.unit (fun i => Fin.elim0 i)

private theorem exceptionHom_unique (E A M : Type u) (onRaise : E → M) (g : A → M)
    (h : exceptionModel E (A ⊕ E) Sum.inr ⟶ exceptionModel E M onRaise)
    (hh : ∀ a, h.val (Sum.inl a) = g a) : h = exceptionHom E A M onRaise g := by
  apply Subtype.ext
  rw [exceptionHom_form E A M onRaise h]
  change Sum.elim (h.val ∘ Sum.inl) onRaise = Sum.elim g onRaise
  congr 1
  exact funext hh

private def exceptionLift (E A : Type u) (M : Model (exceptionTheory E))
    (g : A → M.carrier) : exceptionModel E (A ⊕ E) Sum.inr ⟶ M :=
  ⟨Sum.elim g (fun e => M.ops e PUnit.unit (fun i => Fin.elim0 i)), by
    intro e p args
    cases p
    change M.ops e PUnit.unit _ = M.ops e PUnit.unit _
    congr 1
    funext i
    exact Fin.elim0 i⟩

private noncomputable def exceptionIso (E A : Type u) :
    (freeFunctor (exceptionTheory E)).obj A ≅ exceptionModel E (A ⊕ E) Sum.inr where
  hom := freeHom (exceptionTheory E) A (exceptionModel E (A ⊕ E) Sum.inr) Sum.inl
  inv := exceptionLift E A (freeModel (exceptionTheory E) A) (freeUnit (exceptionTheory E) A)
  hom_inv_id := by
    apply (freeHom_unique (exceptionTheory E) A (freeModel (exceptionTheory E) A)
      (freeUnit (exceptionTheory E) A) _ (fun _ => rfl)).trans
    symm
    apply freeHom_unique
    intro a
    rfl
  inv_hom_id := by
    apply Subtype.ext
    funext t
    cases t with
    | inl a => rfl
    | inr e =>
      exact (freeHom (exceptionTheory E) A (exceptionModel E (A ⊕ E) Sum.inr)
        Sum.inl).property e PUnit.unit (fun i => Fin.elim0 i)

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
public theorem handlers_as_homomorphisms :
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
    := by
  refine ⟨freeFunctor, freeAdj, ?_, ?_⟩
  · intro T A M g
    refine ⟨freeHom T A M g, ?_, ?_, ?_⟩
    · intro a
      rfl
    · intro k hk
      exact freeHom_unique T A M g k hk
    · intro t
      rw [freeAdj_transpose]
  · intro E A
    refine ⟨exceptionIso E A, ?_, ?_, ?_⟩
    · intro a
      rfl
    · intro M onRaise g
      refine ⟨exceptionHom E A M onRaise g, fun _ => rfl, ?_, rfl⟩
      intro k hk
      exact exceptionHom_unique E A M onRaise g k hk
    · intro M onRaise h
      exact exceptionHom_form E A M onRaise h

end AlgebraicEffects
