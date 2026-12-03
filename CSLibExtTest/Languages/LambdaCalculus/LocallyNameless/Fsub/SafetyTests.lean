/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Fsub.Safety

/-!
# Tests for F-sub type safety through the schema

Statement pins for every declaration of `Fsub.Safety`; two closed programs reduced to values and
typed through syntactic soundness, one applying a polymorphic identity at a type strictly below
its bound and one passing an argument through subsumption; the structural-typing instance
applied once; a value that does not reduce; and a stuck closed term that has no type. Tests that
go through a statement of `Fsub.Safety` are proved by applying that statement; every other fact
is proved directly. Variables are natural numbers.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Safety

namespace SafetyTests

open Cslib.LambdaCalculus.LocallyNameless.Fsub

/-! ### Statement pins -/

/-- **Pin: values do not reduce.** -/
theorem value_normal_pin {Var : Type*} :
    ∀ {t : Term Var}, t.Value → Relation.Normal Term.Red t :=
  @value_normal Var

/-- **Pin: typed terms reach only values or reducible terms.** -/
theorem final_or_step_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {t t' : Term Var} {τ : Ty Var}, Typing [] t τ → Relation.ReflTransGen Term.Red t t' →
      t'.Value ∨ ∃ t'', Term.Red t' t'' :=
  @final_or_step Var _ _

/-- **Pin: typed terms never get stuck.** -/
theorem not_stuck_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {t t' : Term Var} {τ : Ty Var}, Typing [] t τ → Relation.ReflTransGen Term.Red t t' →
      ¬ (¬ t'.Value ∧ Relation.Normal Term.Red t') :=
  @not_stuck Var _ _

/-- **Pin: syntactic soundness.** -/
theorem typing_and_final_or_step_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {t t' : Term Var} {τ : Ty Var}, Typing [] t τ → Relation.ReflTransGen Term.Red t t' →
      Typing [] t' τ ∧ (t'.Value ∨ ∃ t'', Term.Red t' t'') :=
  @typing_and_final_or_step Var _ _

/-- **Pin: the structural-typing instance.** -/
theorem structuralTyping_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    Cslib.Languages.TypeSafety.StructuralTyping (Typing (Var := Var))
      (fun Γ (x : Var) σ => ⟨x, Binding.ty σ⟩ :: Γ) (fun t (x : Var) s => t[x := s])
      (fun Γ Δ => ∃ Θ, Δ = Θ ++ Γ ∧ Δ.Wf) (fun _ _ t => t) :=
  structuralTyping

/-! ### Closed programs -/

/-- **The identity at `top`.** The term `λy:⊤. y`. -/
def idTop : Term ℕ := .abs .top (.bvar 0)

/-- **The polymorphic identity.** The term `ΛX<:⊤. λx:X. x`. -/
def polyId : Term ℕ := .tabs .top (.abs (.bvar 0) (.bvar 0))

/-- **A type application at a strict bound.** The program `(ΛX<:⊤. λx:X. x) [⊤→⊤] (λy:⊤. y)`,
which instantiates the bound `⊤` at its proper subtype `⊤ → ⊤`. -/
def prog1 : Term ℕ := .app (.tapp polyId (.arrow .top .top)) idTop

/-- **An application through subsumption.** The program `(λx:⊤. x) (λy:⊤. y)`, whose argument of
type `⊤ → ⊤` is passed at type `⊤`. -/
def prog2 : Term ℕ := .app idTop idTop

/-- **The identity at `top` is locally closed.** -/
theorem idTop_lc : idTop.LC := .abs {} .top (fun _ _ => .var)

/-- **The identity at `top` is a value.** -/
theorem idTop_value : idTop.Value := .abs idTop_lc

/-- **The identity at `top` has type `⊤ → ⊤`.** -/
theorem idTop_typed : Typing [] idTop (.arrow .top .top) :=
  .abs {} (fun _ _ => .var (.ty .empty .top (by simp)) (by simp))

/-- **The polymorphic identity has type `∀X<:⊤. X → X`.** -/
theorem polyId_typed : Typing [] polyId (.all .top (.arrow (.bvar 0) (.bvar 0))) := by
  refine .tabs {} (fun X _ => ?_)
  refine .abs {X} (fun x hx => ?_)
  have hx' : x ≠ X := by simpa using hx
  exact .var (.ty (.sub .empty .top (by simp)) (.var (σ := .top) (by simp)) (by simp [hx']))
    (by simp)

/-- **The first program has type `⊤ → ⊤`.** -/
theorem prog1_typed : Typing [] prog1 (.arrow .top .top) := by
  have h : Typing [] (.tapp polyId (.arrow .top .top))
      (.arrow (.arrow .top .top) (.arrow .top .top)) :=
    .tapp polyId_typed (.top .empty (.arrow .top .top))
  exact .app h idTop_typed

/-- **The first program reduces to the identity at `top`.** -/
theorem prog1_steps : Relation.ReflTransGen Term.Red prog1 idTop := by
  have hpoly : polyId.LC :=
    .tabs {} .top (fun _ _ => .abs {} .var (fun _ _ => .var))
  refine .head (Term.Red.appₗ idTop_lc (Term.Red.tabs hpoly (.arrow .top .top))) ?_
  exact .single (Term.Red.abs (.abs {} (.arrow .top .top) (fun _ _ => .var)) idTop_value)

/-- **Typed answer of the first program.** Its value, the identity at `top`, has the type
`⊤ → ⊤` of the program. -/
theorem prog1_typed_answer : Typing [] idTop (.arrow .top .top) :=
  (typing_and_final_or_step prog1_typed prog1_steps).1

/-- **The second program has type `⊤`.** -/
theorem prog2_typed : Typing [] prog2 .top :=
  .app idTop_typed (.sub idTop_typed (.top .empty (.arrow .top .top)))

/-- **The second program reduces to the identity at `top`.** -/
theorem prog2_steps : Relation.ReflTransGen Term.Red prog2 idTop :=
  .single (Term.Red.abs idTop_lc idTop_value)

/-- **Typed answer of the second program.** Its value has the type `⊤` of the program. -/
theorem prog2_typed_answer : Typing [] idTop .top :=
  (typing_and_final_or_step prog2_typed prog2_steps).1

/-! ### Structural typing, values and stuck terms -/

/-- **Substitution through the interface.** Substituting the identity at `top` for the variable
of `x : ⊤ ⊢ x : ⊤` gives a closed term of type `⊤`. -/
theorem structural_example : Typing ([] : Env ℕ) ((Term.fvar 0)[0 := idTop]) .top :=
  structuralTyping.subst (Γ := []) (x := 0) (A := .top) (B := .top)
    (.var (.ty .empty .top (by simp)) (by simp))
    (.sub idTop_typed (.top .empty (.arrow .top .top)))

/-- **A value does not reduce.** The identity at `top` has no step. -/
theorem idTop_normal : Relation.Normal Term.Red idTop :=
  value_normal idTop_value

/-- **A stuck term.** The term `(inl (λy:⊤. y)) (λy:⊤. y)` applies a left injection. -/
def stuck : Term ℕ := .app (.inl idTop) idTop

/-- **The stuck term is not a value.** -/
theorem stuck_not_value : ¬ stuck.Value := by
  intro h
  cases h

/-- **The stuck term does not reduce.** -/
theorem stuck_normal : Relation.Normal Term.Red stuck := by
  rintro ⟨t', h⟩
  cases h with
  | appₗ _ h =>
    cases h with
    | inl h => cases h
  | appᵣ _ h => cases h

/-- **The stuck term has no type.** No type `τ` types `(inl (λy:⊤. y)) (λy:⊤. y)` in the empty
context, since a typed term never gets stuck. -/
theorem stuck_untyped (τ : Ty ℕ) : ¬ Typing [] stuck τ :=
  fun h => not_stuck h .refl ⟨stuck_not_value, stuck_normal⟩

end SafetyTests

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Safety
